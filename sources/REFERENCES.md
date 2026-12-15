# References

## Primary source

- E. Noether, *Der Endlichkeitssatz der Invarianten endlicher Gruppen*, Math. Ann. **77** (1916),
  89–92. English translation: `Noether1916_finiteness_invariants_finite_groups.pdf`.
  Formalized in `lean/Noether/PaperVersion.lean` (§2).

## The modern proof (`lean/Noether/ModernVersion.lean`)

**How it was written.** The modern proof was written from standard background knowledge of
invariant theory. No external documents were consulted or downloaded while writing it. It is
the textbook rendering of Noether's (and Fischer's) §2 argument:
- the Reynolds operator `ρ(f) = |G|⁻¹ ∑_g g • f`;
- reduction to orbit sums of monomials;
- power sums via Newton's identities;
- the degree bound `β(K[V]^G) ≤ |G|` in characteristic zero.

The references below are standard places where this proof and its context appear. They are
given for the reader. They were not used as working documents.

- B. Sturmfels, *Algorithms in Invariant Theory*, Texts and Monographs in Symbolic Computation,
  Springer, 1993 (2nd ed. 2008), §2.1. Noether's theorem for finite groups, proved with the
  Reynolds operator and power sums, essentially as in `ModernVersion.lean`.
- H. Derksen, G. Kemper, *Computational Invariant Theory*, Encyclopaedia of Mathematical
  Sciences 130, Springer, 2002 (2nd ed. 2015), Chapter 3 (invariant theory of finite groups).
  Covers the Reynolds operator, Noether's degree bound and the Noether number `β`.
- L. Smith, *Polynomial Invariants of Finite Groups*, A K Peters, 1995. General background on
  rings of invariants of finite groups.

The paper's proof (and the one formalized here) requires characteristic 0. For the extension
of the bound to characteristic not dividing `|G|`, which needs a different proof:
- P. Fleischmann, *The Noether bound in invariant theory of finite groups*, Adv. Math. **156**
  (2000), 23–32.
- J. Fogarty, *On Noether's bound for polynomial invariants of a finite group*, Electron. Res.
  Announc. Amer. Math. Soc. **7** (2001), 5–7.

## Mathlib (used directly in the Lean development)

Mathlib files, at the revision pinned in `lean/lake-manifest.json`, whose results the proofs
use:

| Mathlib file | Used for |
|---|---|
| `Mathlib/RingTheory/MvPolynomial/Symmetric/NewtonIdentities.lean` | Newton's identities `mul_esymm_eq_sum`, `psum_eq_mul_esymm_sub_sum` (power sums step) |
| `Mathlib/RingTheory/MvPolynomial/Symmetric/Defs.lean` | `esymm`, `psum`, `psum_zero` |
| `Mathlib/Data/Nat/Choose/Multinomial.lean` | multinomial theorem `Finset.sum_pow_eq_sum_piAntidiag`, `Nat.multinomial_pos` |
| `Mathlib/Algebra/Algebra/Subalgebra/Operations.lean` | `FixedPoints.subalgebra` (the invariant ring) |
| `Mathlib/Algebra/MvPolynomial/Eval.lean` | `mapAlgHom`, `range_mapAlgHom`, `Algebra.adjoin_range_eq_range_aeval` |
| `Mathlib/Algebra/MvPolynomial/Basic.lean` | `coeffsIn`, `as_sum`, `monomial_eq`, coefficient lemmas |
| `Mathlib/Algebra/MvPolynomial/Degrees.lean` | `totalDegree` bounds |
