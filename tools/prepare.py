"""Prepare and check the TCS-6556 project. Does not submit anything."""
import argparse, hashlib, json, os, platform, re, shutil, subprocess, tempfile
from pathlib import Path
from verify import ROOT, verify

LEAN = "4.33.1"
STEM = f"lean-{LEAN}-linux"
SHA = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
REV = "0df444a360eaa60ab8c11dca51a86af692955474"
BASE = ROOT / ".lake"
BIN = BASE / "toolchains" / STEM / "bin"
MODS = ["Mathlib.Analysis.SpecialFunctions.Log.Base", "Mathlib.Data.Fintype.Powerset",
        "Mathlib.Data.Nat.Factorial.Basic", "Mathlib.Data.Nat.Lattice",
        "Mathlib.Algebra.Group.Fin.Basic", "Mathlib.Tactic.Linarith", "Mathlib.Tactic.Ring"]

def run(*cmd, cwd=ROOT, capture=False):
    if capture:
        return subprocess.check_output(cmd, cwd=cwd, text=True, encoding="utf8").strip()
    print("+", *cmd, flush=True)
    subprocess.run(cmd, cwd=cwd, check=True)

def local_lean():
    if platform.system() != "Linux" or platform.machine() not in ("x86_64", "amd64"):
        raise SystemExit("--local-lean supports Linux x86_64 only. Use elan on other platforms.")
    folder = BIN.parents[1]
    folder.mkdir(parents=True, exist_ok=True)
    name = STEM + ".tar.zst"
    archive = folder / name
    if not archive.exists():
        url = f"https://github.com/leanprover/lean4/releases/download/v{LEAN}/{name}"
        partial = archive.with_suffix(".part")
        run("curl", "-fsSL", "--retry", "3", "--proto", "=https", url, "-o", str(partial))
        partial.rename(archive)
    sha = hashlib.sha256()
    with archive.open("rb") as f:
        for buf in iter(lambda: f.read(2**20), b""):
            sha.update(buf)
    if sha.hexdigest() != SHA:
        raise SystemExit(f"Lean archive failed verification: {archive}")
    with tempfile.TemporaryDirectory(dir=folder) as td:
        run("tar", "--zstd", "-xf", str(archive), "-C", td)
        (Path(td) / STEM).rename(BIN.parent)

def git(folder, *args, capture=False):
    return run("git", "-c", "http.version=HTTP/1.1", *args, cwd=folder, capture=capture)

def packages(check_only):
    deps = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf8"))["packages"]
    parent = BASE / "packages"
    parent.mkdir(parents=True, exist_ok=True)
    if not any(p["name"]=="mathlib" and p["rev"]==REV for p in deps):
        raise SystemExit("Unexpected Mathlib revision.")
    for pkg in deps:
        name, rev, url = (pkg[k] for k in ("name", "rev", "url"))
        if not re.fullmatch(r"[a-zA-Z0-9_-]+", name) or not re.fullmatch(r"[0-9a-f]{40}", rev) or not url.startswith("https://github.com/"):
            raise SystemExit(f"Unexpected entry {name}.")
        d = parent / name
        if not d.exists() and not check_only:
            with tempfile.TemporaryDirectory(dir=parent) as td:
                tmp = Path(td) / "repo"
                tmp.mkdir()
                git(tmp, "init", "-q")
                git(tmp, "remote", "add", "origin", url)
                git(tmp, "fetch", "--quiet", "--depth=1", "origin", rev)
                git(tmp, "checkout", "-q", "--detach", "FETCH_HEAD")
                tmp.rename(d)
        if not (d / ".git").exists() or git(d, "rev-parse", "HEAD", capture=True) != rev:
            raise SystemExit(f"Missing or different dependency: {name}. No existing checkout overwritten.")
        if git(d, "status", "--porcelain", "--untracked-files=no", capture=True):
            raise SystemExit(f"Tracked dependency files changed: {name}.")
    print(f"Checked {len(deps)} Git revisions.", flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-lean", action="store_true", help="fetch a verified Linux x86_64 toolchain into .lake")
    parser.add_argument("--recheck", action="store_true", help="skip the initial downloads and cache fetch")
    args = parser.parse_args()
    verify()
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    if os.environ.get("SSL_CERT_FILE") and Path(os.environ["SSL_CERT_FILE"]).is_file():
        os.environ.setdefault("GIT_SSL_CAINFO", os.environ["SSL_CERT_FILE"])
    if args.local_lean and not (BIN/"lake").exists() and not args.recheck:
        local_lean()
    if (BIN/"lake").exists():
        os.environ["PATH"] = str(BIN) + os.pathsep + os.environ["PATH"]
    if not shutil.which("lake") or not shutil.which("lean"):
        raise SystemExit("Install elan or use --local-lean on Linux x86_64.")
    version = run("lean", "--version", capture=True)
    print(version, flush=True)
    if f"version {LEAN}," not in version:
        raise SystemExit("Unexpected Lean version.")
    packages(args.recheck)
    if not args.recheck:
        run("lake", "exe", "cache", "get", *MODS)
    run("lake", "build", "Reach285")
    for test in ["Target", "Seed", "Bridge", "Comm", "Final"]:
        run("lake", "env", "lean", "-DautoImplicit=false", f"checks/{test}.lean")

if __name__ == "__main__":
    main()
