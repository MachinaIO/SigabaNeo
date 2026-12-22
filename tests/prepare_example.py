"""Copy the example to a new Lake project using an already provisioned local Core."""
import argparse
import json
import shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests/integration/ExampleProject"


def prepare(destination: Path, core: Path = ROOT, *, image_path: Path | None = None) -> Path:
    """Offline equivalent of resolving the fixture's sole path dependency with Lake."""
    core = core.resolve()
    if (FIXTURE / "lean-toolchain").read_bytes() != (core / "lean-toolchain").read_bytes():
        raise ValueError("example and Core must use the same lean-toolchain")
    project = shutil.copytree(FIXTURE, destination, ignore=shutil.ignore_patterns(
        ".lake", "lake-manifest.json", ".git"))
    # An image uses the same manifest with its own fixed path and no host package cache.
    visible = core if image_path is None else image_path
    config = project / "lakefile.toml"
    config.write_text(config.read_text().replace('"../../.."', json.dumps(str(visible))))
    pins = json.loads((core / "lake-manifest.json").read_text())
    if image_path is None:
        packages = project / ".lake/packages"
        packages.mkdir(parents=True)
        for dep in pins["packages"]:
            name = dep["name"].strip("«»")
            (packages / name).symlink_to((core / ".lake/packages" / name).resolve(strict=True))
    pins.update(name="ExampleProject", packages=[
        dict(name="SigabaNeo", type="path", scope="", dir=str(visible), inherited=False,
             configFile="lakefile.toml", manifestFile="lake-manifest.json"),
        *(dict(dep, inherited=True) for dep in pins["packages"]),
    ])
    (project / "lake-manifest.json").write_text(json.dumps(pins, indent=1) + "\n")
    return project


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--core", type=Path, default=ROOT)
    args = parser.parse_args()
    print(prepare(args.destination, args.core))
