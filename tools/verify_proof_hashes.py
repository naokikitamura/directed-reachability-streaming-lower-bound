"""Cross-platform immutable checkpoint hash verifier."""
from pathlib import Path
import hashlib
root = Path(__file__).resolve().parent.parent
lines = (root/'checks/proof10.sha256').read_text(encoding='utf8').splitlines()
for line in lines:
    sha, rel = line.split('  ', 1)
    path = root / rel
    if hashlib.sha256(path.read_bytes()).hexdigest() != sha:
        raise SystemExit(f"SHA-256 mismatch: {rel}")
print(f"Verified {len(lines)} frozen proof/configuration files.")
