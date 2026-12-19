"""Run every finite example with a fresh interpreter. No extra packages."""
from pathlib import Path
import subprocess
import sys

CHECKS = (
    "order/check.py", "minimum/check.py", "reflection/check.py",
    "reflection/lift.py", "threshold/check.py",
    "companion/check.py", "companion/certificates.py",
)


def main():
    root = Path(__file__).resolve().parent / "papers"
    for script in CHECKS:
        print(f"\n--- {script} ---", flush=True)
        command = [sys.executable, "-I", "-B", "-X", "utf8", str(root / script)]
        if script == "companion/check.py":
            command.append("--cross-check")
        subprocess.run(command, cwd=root, check=True)
    print(f"\nPassed {len(CHECKS)} finite checks.")


if __name__ == "__main__":
    main()
