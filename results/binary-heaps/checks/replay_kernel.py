#!/usr/bin/env python3
"""Replay each topic module, limiting concurrent Lean environments.

Run from the project root with lake env python3 checks/replay_kernel.py.
"""
import os
from pathlib import Path
import subprocess

modules = ["HeapBounds." + path.stem for path in sorted(Path("HeapBounds").glob("*.lean"))]
env = {**os.environ, "LEAN_NUM_THREADS": "1"}
# The largest reductions have sizeable transient expression caches.
# Drop the whole process between them, including when replaying a clean build.
separate = {"HeapBounds.ReflectDepth", "HeapBounds.ReflectSeven", "HeapBounds.ReflectEight",
            "HeapBounds.StakeFirst", "HeapBounds.StakeSecond", "HeapBounds.CloseTwin"}
separate.update("HeapBounds." + name for name in (
    "FirstRest", "RollRestPanel", "FreeCheck", "FaceRight0", "FaceRight1",
    "FaceLeft0", "FaceLeft1", "ScoreRollBegin", "ScoreRollEnd",
))
ordinary = [name for name in modules if name not in separate]
for start in range(0, len(ordinary), 6):
    subprocess.run(["leanchecker", "--verbose", *ordinary[start:start+6]], env=env, check=True)
for name in modules:
    if name in separate:
        subprocess.run(["leanchecker", "--verbose", name], env=env, check=True)
print(f"Replayed {len(modules)} library modules. The umbrella file only imports and prints.")
