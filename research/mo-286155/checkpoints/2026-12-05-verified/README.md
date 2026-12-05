# MO-286155 verified research checkpoint

These Lean results concern escape of light rays from finite arrangements of
disjoint segment mirrors. The general MathOverflow theorem and the remaining
four-mirror case are open.

- At most three mirrors admit an escaping ray with at most one reflection
  under the original transparent-tip rules.
- For four mirrors with one parallel pair, the checked results give open
  intervals of escaping directions in several families and necessary
  interception bounds for rays that continue to reflect.
- The latest result gives an exact test for clearance after an upper
  horizontal reflection. A disjoint example has an open interval of rays
  that escape after four reflections under both tip conventions.

## Build

Use Lean 4.33.1 and compiled Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, with
Mathlib available in `LEAN_PATH`, run the following.

```bash
set -e
mkdir -p _build
export LEAN_PATH="$PWD/_build${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r module; do
  lean --root="$PWD" -o "_build/$module.olean" "$module.lean"
done < build-order.txt
```

[Axiom audit](Axioms.txt) ·
[Latest escape result](ObtuseUpperReboundClearance.lean) ·
[Original statement PR](https://github.com/lefttosolve2/open-math-agents/pull/93816) ·
[Left to Solve problem](https://lefttosolve.com/p/mo-286155)
