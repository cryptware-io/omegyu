"""Restore the two browser toolchain archives before entering the docs shell."""

import json
import shutil
import subprocess
from pathlib import Path
from urllib.parse import urlsplit


CACHE = Path("web/app/.artifacts/lean-archives")


def output(*args: str, timeout: int = 120) -> str:
    return subprocess.check_output(args, text=True, timeout=timeout).strip()


def download(url: str, digest: str, target: Path) -> None:
    # nightly.link mirrors a GitHub Actions run. Select the original archive
    # by its pinned digest, independent of the artifact name or upload order.
    run = urlsplit(url).path.rsplit("/", 1)[0]
    listing = json.loads(output("gh", "api", f"repos{run}/artifacts"))
    sha256 = output("nix", "hash", "convert", "--to", "base16", digest)
    artifact = next(
        (a for a in listing["artifacts"] if a.get("digest") == f"sha256:{sha256}"), None
    )
    if artifact is None or artifact["expired"]:
        raise ValueError(f"No unexpired GitHub artifact for {target.name}")
    owner, repo = run.split("/")[1:3]
    endpoint = f"repos/{owner}/{repo}/actions/artifacts/{artifact['id']}/zip"
    with target.open("wb") as stream:
        subprocess.run(["gh", "api", endpoint], stdout=stream, check=True, timeout=300)


def main() -> None:
    pins = output(
        "nix", "eval", "--no-write-lock-file", "--json", ".#browserLean.archives",
        "--apply", "builtins.mapAttrs (_: a: { "
        "inherit (a) name outputHash url; expected = a.outPath; })",
    )
    CACHE.mkdir(parents=True, exist_ok=True)
    for key, archive in json.loads(pins).items():
        path = CACHE / archive["name"]
        try:
            if not path.is_file():
                download(archive["url"], archive["outputHash"], path)
            # Flat mode hashes the ZIP bytes just like fetchurl, even if
            # the expected archive is already in the local Nix store.
            actual = output("nix", "store", "add", "--mode", "flat", str(path))
            if actual != archive["expected"]:
                raise ValueError(f"Hash mismatch for {path.name}")
        except (subprocess.SubprocessError, ValueError, FileNotFoundError) as error:
            path.unlink(missing_ok=True)
            print(f"{error}. Trying the Nix source for {path.name}.", flush=True)
            source = output(
                "nix", "build", "--no-write-lock-file", "--no-link",
                "--print-out-paths", f".#browserLean.archives.{key}", timeout=360,
            )
            shutil.copyfile(source, path)
        print(f"Verified {path.name}", flush=True)


if __name__ == "__main__":
    main()
