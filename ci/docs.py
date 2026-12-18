"""Check local Markdown links and package coordinates without contacting GitHub."""

from pathlib import Path
import re
import subprocess
import tomllib
from urllib.parse import unquote, urlsplit


def prose(path: Path) -> str:
    return re.sub(r"^```.*?^```[ \t]*$", "", path.read_text(), flags=re.S | re.M)


def anchors(path: Path) -> set[str]:
    headings = re.findall(r"^#+ (.+)$", prose(path), re.M)
    return {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings}


def main() -> None:
    paths = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "*.md"], timeout=10
    ).decode().split("\0")
    errors = []
    count = 0
    for item in filter(None, paths):
        path = Path(item)
        for link in re.findall(r"\]\(([^)\s]+)\)", prose(path)):
            ref = urlsplit(link)
            if ref.scheme or ref.netloc:
                continue
            target = path.parent / unquote(ref.path) if ref.path else path
            count += 1
            if not target.exists():
                errors.append(f"{item} has no target for {link}")
            elif ref.fragment and target.suffix == ".md":
                if unquote(ref.fragment) not in anchors(target):
                    errors.append(f"{item} links to a missing heading in {link}")

    package = tomllib.loads(Path("lakefile.toml").read_text())
    toolchain = Path("lean-toolchain").read_text().strip()
    for file in ("README.md", "docs/getting-started.md"):
        text = Path(file).read_text()
        samples = re.findall(r"```toml\n(.*?)```", text, re.S)
        expected = {"name": package["name"], "git": package["releaseRepo"],
                    "rev": "v" + package["version"]}
        if not any(tomllib.loads(s).get("require") == [expected] for s in samples):
            errors.append(f"{file} needs the current Lake dependency")
    guide = Path("docs/getting-started.md").read_text()
    if f"lake +{toolchain} new counter lib" not in guide:
        errors.append("Update the toolchain in the new project command")
    if f'omegyu-{package["version"]}-foundry.tar.gz' not in guide:
        errors.append("Update the starter archive in the download command")
    template = Path("nix/native-template")
    if (template / "lean-toolchain").read_text().strip() != toolchain:
        errors.append("Update the native template's Lean toolchain")
    native_url = (f'git+{package["releaseRepo"]}?ref=refs/tags/v{package["version"]}'
                  '&submodules=1')
    for file in (template / "flake.nix", Path("lean/native/README.md")):
        if native_url not in file.read_text():
            errors.append(f"Update the native dependency in {file}")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Checked {count} local links, the Lake dependency and both starters.")


if __name__ == "__main__":
    main()
