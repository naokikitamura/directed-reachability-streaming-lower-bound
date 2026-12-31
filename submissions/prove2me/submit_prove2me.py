#!/usr/bin/env python3
"""Local submission helper for the verified direct disproof. Dry run by default.
Use your own Prove2Me account. No credentials are saved or printed.
The --submit action publishes a public contribution; it requires explicit
interactive confirmation and is never retried automatically.
"""
import argparse
import getpass
import hashlib
import json
import re
import secrets
import uuid
from pathlib import Path
from urllib import request, error, parse

ROOT = Path(__file__).resolve().parent
BASE = "https://prove2.me/api/v1"
TARGET = "497f44ce-e0b0-5318-b231-1e1e68325eeb"
NAME = "TCS500.Atlas.TCS6556"
REV = "0df444a360eaa60ab8c11dca51a86af692955474"
RECEIPT = ROOT / "submission_receipt.json"
SENT_MARKER = ROOT / "submission_attempt.json"

class NoRedirect(request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        return None

OPENER = request.build_opener(NoRedirect())

def api(path, token=None, data=None, content_type=None):
    if not path.startswith("/") or path.startswith("//"):
        raise ValueError("Only fixed Prove2Me API paths are allowed")
    headers = {"Accept": "application/json"}
    if token:
        headers["Authorization"] = "Bearer " + token
    if content_type:
        headers["Content-Type"] = content_type
    req = request.Request(BASE + path, data=data, headers=headers)
    try:
        with OPENER.open(req, timeout=90) as res:
            return json.loads(res.read())
    except error.HTTPError as e:
        # Never print request headers, API keys, or a possibly echoed credential.
        raise SystemExit(f"HTTP {e.code} for {path}. Check account/API documentation.") from None
    except (error.URLError, TimeoutError) as e:
        raise SystemExit("Network failure. Check your connection; do not resubmit an uncertain POST.") from None

def access_token():
    key = getpass.getpass("Prove2Me API key (input hidden): ").strip()
    if not key.startswith("p2m_"):
        raise SystemExit("Expected an API key from your account menu.")
    res = api("/agent/refresh", data=json.dumps({"api_key": key}).encode(),
              content_type="application/json")
    token = res.get("access_token")
    if not isinstance(token, str) or not token:
        raise SystemExit("No access token received. Check the current API docs.")
    print("Authenticated. API version:", res.get("version", "(not reported)"))
    return token

def validate_payload():
    solution = (ROOT/"solution.lean").read_bytes()
    meta = json.loads((ROOT/"solution.manifest.json").read_text(encoding="utf8"))
    sha = hashlib.sha256(solution).hexdigest()
    if sha != meta.get("solution_sha256") or meta.get("target_id") != TARGET:
        raise SystemExit("Payload hash or target mismatch. Do not submit.")
    if meta.get("proof_type") != "disprove":
        raise SystemExit("Incorrect proof type.")
    explanation = (ROOT/"explanation.md").read_bytes()
    print("Theorem:", NAME, TARGET)
    print("Proof type: disprove")
    print("Payload:", len(solution), "bytes; SHA-256:", sha)
    return solution, explanation, sha

def target_check(token):
    t = api("/theorems/" + TARGET, token)
    if (t.get("theorem_id") != TARGET or t.get("theorem_name") != NAME or
        t.get("mathlib_rev") != REV or t.get("deprecated_at")):
        raise SystemExit("Target ID/name, environment or status differs from the frozen reference. Review manually.")
    statement = " ".join(t.get("formal_statement", "").split())
    expected = "theorem TCS500.Atlas.TCS6556 : AtlasA.Stream.TCS6556 := by sorry"
    if statement != expected:
        raise SystemExit("The live formal statement differs from the archived statement. Review manually.")
    preamble = t.get("preamble", "")
    if "Definitions.Def_TCS500_A_Streams" not in preamble:
        raise SystemExit("The live preamble differs from the expected import. Review manually.")
    print("Live formal statement:", statement)
    print("Live preamble:", preamble)
    print("Live status:", t.get("status"))
    return t

def multipart(solution, explanation):
    boundary = "----TCS285-" + secrets.token_hex(24)
    out = bytearray()
    for key, body, filename in (("theorem_id",TARGET.encode(),None),
                                ("proof_type",b"disprove",None),
                                ("explanation",explanation,None),
                                ("file",solution,"solution.lean")):
        out.extend(("--"+boundary+"\r\n").encode())
        disp = f'Content-Disposition: form-data; name="{key}"'
        if filename:
            disp += f'; filename="{filename}"\r\nContent-Type: application/octet-stream'
        out.extend((disp+"\r\n\r\n").encode())
        out.extend(body+b"\r\n")
    out.extend(("--"+boundary+"--\r\n").encode())
    return bytes(out), "multipart/form-data; boundary="+boundary

def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--check", action="store_true", help="authenticate and inspect the target; no upload")
    g.add_argument("--submit", action="store_true", help="publish the proof after target checks and confirmation")
    g.add_argument("--poll", metavar="SUBMISSION_ID", help="read the verdict for an existing submission")
    a = p.parse_args()
    solution, explanation, sha = validate_payload()
    if not (a.check or a.submit or a.poll):
        print("Dry run: no network request, no publication.")
        return
    token = access_token()
    if a.poll:
        sid = str(uuid.UUID(a.poll))
        r = api("/verify?" + parse.urlencode({"submission_id": sid}), token)
        print(json.dumps({k:r.get(k) for k in ("id","theorem_id","status","error_message")}, ensure_ascii=False, indent=2))
        return
    t = target_check(token)
    if not a.submit:
        print("Read-only check completed. Nothing was submitted.")
        return
    if t.get("status") != "Open":
        raise SystemExit("Target is no longer Open. Check existing submissions and discuss with the maintainers.")
    if RECEIPT.exists() or SENT_MARKER.exists():
        raise SystemExit("A prior submission or attempt exists. Check your account history; do not duplicate requests.")
    print("PUBLIC contribution: the proof and explanation may become publicly visible, including failed attempts.")
    print("Confirm rights, author attribution, and https://prove2.me/terms before proceeding.")
    if input('Type "PUBLISH TCS-6556" to authorize submission: ').strip() != "PUBLISH TCS-6556":
        raise SystemExit("Cancelled. Nothing was submitted.")
    body, ct = multipart(solution, explanation)
    SENT_MARKER.write_text(json.dumps({"theorem_id":TARGET,"solution_sha256":sha,
                                      "status":"attempt authorized; check account if result unknown"},indent=2)+"\n")
    r = api("/verify", token, body, ct)
    # Preserve only the response fields necessary for safe follow-up.
    safe = {k:r.get(k) for k in ("submission_id","status","message")}
    safe["solution_sha256"] = sha
    RECEIPT.write_text(json.dumps(safe, ensure_ascii=False,indent=2)+"\n",encoding="utf8")
    print(json.dumps(safe,ensure_ascii=False,indent=2))
    if not r.get("submission_id"):
        print("No submission ID returned. Inspect your account before another attempt.")
    else:
        print("Poll later with --poll",r["submission_id"])

if __name__ == "__main__":
    main()
