#!/usr/bin/env python3
"""Initialize a NanoClimb workspace for a Sigaba submission without starting agents."""

import argparse
from contextlib import ExitStack
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import judge  # noqa: E402
import score_circuit  # noqa: E402
from sigaba_runtime import Failure  # noqa: E402


def positive(value):
    if int(value) < 1:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return int(value)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path, help="new workspace for NanoClimb")
    parser.add_argument("--project", type=Path, required=True, help="local Lake project")
    parser.add_argument("--submission", required=True, help="qualified submission theorem")
    parser.add_argument("--module", help="declaring module, defaults to the theorem name")
    score_circuit.add_objective(parser)
    parser.add_argument("--keep", action="append", metavar="FILE",
                        help="editable project-relative Lean file (repeatable). Defaults to the "
                             "submission module and its imported submodules")
    parser.add_argument("--brief", type=Path, help="append instructions from a text file")
    parser.add_argument("--jobs", type=positive, default=1, help="compiler jobs per evaluation")
    parser.add_argument("--eval-timeout", type=positive, default=3600, help="seconds per evaluation")
    args = parser.parse_args()
    sys.setrecursionlimit(12000)
    try:
        obj = score_circuit.objective(args)
        binary = os.getenv("NANOCLIMB_BIN", "nanoclimb")
        if not shutil.which(binary):
            parser.error(f"executable not found: {binary}")
        goal = (f"Improve {args.submission} for the fixed problem {obj['problem']}. "
                f"Preserve the theorem {args.submission}.nandCosts for the actual circuits. "
                "In the submission DSL, update the nandCosts table and proof for all algorithms. "
                "Minimize eventual NAND counts in priority order "
                f"{', '.join(obj['order'])}. Preserve proofs and the trust boundary. "
                "Use nanoclimb-eval to checkpoint candidates. Final acceptance requires sigaba verify.")
        if args.brief:
            goal += "\n\n" + args.brief.read_text()

        # Only clean up a workspace we just created, including on a failed native init.
        with ExitStack() as cleanup:
            args.directory.mkdir(mode=0o700, parents=True)
            run = args.directory.resolve()
            cleanup.callback(shutil.rmtree, run)
            cache = run / ".nanoclimb/sigaba"
            task = judge.prepare(run, cache, args, obj)
            evaluator = shlex.join([sys.executable, "-I", "-B", str(HERE / "judge.py"),
                                    str(cache), judge.task_id(task)])
            keep = [arg for path in task["keep"] for arg in ("--keep", path)]
            subprocess.run([binary, "init", "--cd", run, *keep, "--eval", evaluator, "--min",
                            "--unit", "algorithm-score", "--eval-timeout", str(args.eval_timeout),
                            "--", goal], check=True)
            cleanup.pop_all()
        print(shlex.join([binary, "run", "--cd", str(run), "--no-apply"]) +
              ' --nc "$WORKER" --model "$MODEL"', file=sys.stderr)
    except subprocess.CalledProcessError as exc:
        sys.exit(exc.returncode)
    except (Failure, OSError, ValueError, KeyError, TypeError, AttributeError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
