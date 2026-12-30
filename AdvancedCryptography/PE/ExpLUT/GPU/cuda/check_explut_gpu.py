#!/usr/bin/env python3
"""Check ExpLUT's GPU profiles and the combined mxx shared IR coverage."""

from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT.parents[3]
STD = PROJECT.parent / "SigabaNeoStd/Lattices/GPU/cuda"
sys.path.insert(0, str(STD))

from check_gpu import check, git_bytes, parse_args, read_catalog, require, shared_ids


def main():
    args = parse_args(__doc__)
    std, app = read_catalog(STD), read_catalog(ROOT)
    generic = std["proofs"]["shared"].keys()
    samplers = app["proofs"]["shared"].keys()
    require(samplers == {"mxx.trapdoor_sample", "mxx.preimage_sample"}, "wrong ExpLUT sampler set")
    std_ids = generic | std["proofs"]["additional"].keys()
    app_ids = samplers | app["proofs"]["additional"].keys()
    require(not (std_ids & app_ids), "duplicate standard and application profiles")
    ids = generic | samplers
    require(len(ids) == 32, "incomplete shared IR catalog")
    if args.mxx:
        expected = shared_ids(args.mxx, std)
        require(ids == expected, f"shared IR mismatch: {ids ^ expected}")
        for module in app["modules"]:
            rev = app["sources"][module["source"]]["commit"]
            spec = git_bytes(args.mxx, rev, "schemes/pe/explut/ExpLUT/TileSpec.lean").decode()
            for entry in module["entries"]:
                require('"' + entry["opId"] + '"' in spec, entry["opId"])
    with tempfile.TemporaryDirectory() as tmp:
        check(args, Path(tmp), ROOT, app)
        if args.lean:
            subprocess.run(["lake", "env", "lean", "--run", "../tests/GPU.lean",
                            "--explut", "--images", tmp], cwd=PROJECT, check=True)
    print(f"Matched {len(generic)} standard and {len(samplers)} ExpLUT profiles to {len(ids)} shared IR IDs.")


if __name__ == "__main__":
    main()
