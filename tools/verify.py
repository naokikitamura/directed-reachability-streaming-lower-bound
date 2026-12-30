"""Check the reference material and the four Lean definitions using only Python."""
from pathlib import Path
import json, hashlib, re

ROOT = Path(__file__).resolve().parents[1]

def check(b, digest, name):
    if hashlib.sha256(b).hexdigest() != digest:
        raise SystemExit("SHA-256 mismatch: " + name)

def verify():
    lines = (ROOT / "reference/fixed.sha256").read_text(encoding="utf8").splitlines()
    for line in lines:
        digest, path = line.split("  ", 1)
        check((ROOT / path).read_bytes(), digest, path)
    sources = json.loads((ROOT / "reference/hashes.json").read_text(encoding="utf8"))
    for record in sources.values():
        rel = record["local"]
        b = (ROOT / rel).read_bytes()
        check(b, record["local_sha256"], rel)
        start = re.search(rb"^import ", b, re.M).start()
        check(b[start:].rstrip(b"\n")+b"\n", record["platform_body_sha256"], rel+" body")
    print(f"Verified {len(lines)} fixed files and {len(sources)} Lean definitions.", flush=True)

if __name__ == "__main__":
    verify()
