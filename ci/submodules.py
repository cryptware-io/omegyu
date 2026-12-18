"""Fetch the commits recorded in the checkout before Nix reads the flake."""

import subprocess
import time


def main() -> None:
    command = ["git", "submodule", "update", "--init", "--checkout", "--depth=1"]
    for delay in (0, 5, 15):
        if delay:
            print(f"Retrying submodule checkout in {delay} seconds.", flush=True)
            time.sleep(delay)
        try:
            subprocess.run(command, check=True, timeout=120)
            return
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as error:
            print(error, flush=True)
    raise SystemExit("Submodule checkout failed after three attempts.")


if __name__ == "__main__":
    main()
