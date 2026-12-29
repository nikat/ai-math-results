# Adaptive comparisons for binary heap construction

The [arbitrary-size wrapper](complete.py) calls the [builder](builder.py) on perfect inputs. The comparison count includes completion. The tests cover permutations, heap order, comparison counts, small-block laws, boundary shapes, guarded transitions and the order of the early tests.

The refined calculation gives the interval **[1.518976305912613, 1.518976305944523]** for the limiting mean per key. [The Lean proof](../../HeapBounds/AdaptiveConstruction.lean) establishes the existence of a family with a rate in this interval using product quotas at heights 6 through 8. See the [verification guide](../../VERIFICATION.md) for the scope of the proof and the Python checks.

## Reproduction

Run from this directory with CPython 3.12 and assertions enabled. No packages are required.

```sh
python3 builder.py
python3 check.py
python3 check_shape.py
python3 check_rotation.py
python3 check_paths.py
python3 check_early.py
python3 check_laws.py
python3 check_first.py
python3 bound.py --base > base.log
python3 bound.py > bound.log
python3 adaptive_exact.py > adaptive.log
python3 upper.py --control > control.log
python3 first.py > first.log
python3 upper.py > upper.log
for part in base adaptive merges first
do
    python3 refine.py "$part" > "refined-$part.log" || exit 1
done
python3 refine.py sum > refined.log
python3 analytic.py > analytic.log
python3 target.py
```
