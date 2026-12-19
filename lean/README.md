# Algebraic verification

The three modules use Lean 4.19.0 and the mathlib commit pinned in [lakefile.toml](lakefile.toml). The aggregate import is [RealExt.lean](RealExt.lean).

* [Grid](RealExt/Grid.lean) has five theorems. They check the symmetric cocycle identities for a defect, the kernel calculation for the corrected section, the lattice identity with an abstract additive lattice map, and the four-term doubling calculation from symmetry and the cocycle identity.
* [Carry](RealExt/Carry.lean) has seven theorems. They prove the bounds for the centered fractional part, the carry formula and range, the cocycle and symmetry equations, and the weighted carry identity over the reals.
* [Lifting](RealExt/Lifting.lean) has six theorems. They relate defects of functions to a lifting problem. In particular, `kernel_primitive_iff` proves both implications for any homomorphism of abelian groups. It makes no assumption on continuity or measurability of the functions.

The almost everywhere corrections, convergence in measure, uniform estimates, path argument, classification, Borel complexity, Banach range theorem, and real embedding are mathematical arguments in the [paper](../paper.pdf). The Lean files check selected algebraic steps.

With Lean, Git, Python 3, and the pinned mathlib dependencies available, run the following from this directory.

```sh
lake update
lake exe cache get
lake env python verify.py
```

[verify.py](verify.py) compiles the four source files in a fresh directory and queries the axioms of each named theorem. The [record](verification.txt) gives source hashes and axiom dependencies. The finite tests run separately with Python.
