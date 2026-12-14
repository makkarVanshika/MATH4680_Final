module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.CharZero.Defs

/-!
# Noether's finiteness theorem — statement following the paper

E. Noether, *Der Endlichkeitssatz der Invarianten endlicher Gruppen*,
Math. Ann. 77 (1916), 89–92, §2.

We follow the paper's notation as closely as possible.

* The finite group `𝔥` consists of the `h` invertible matrices `A₁, …, A_h`
  (here: a finite subgroup `G` of `GL (Fin n) K`, and `h = Fintype.card G`).
* `A_k` carries the row `(x) = (x₁, …, xₙ)` to the row `(x⁽ᵏ⁾)` with entries
  `xᵢ⁽ᵏ⁾ = ∑_ν a⁽ᵏ⁾_{iν} x_ν`  (`Noether.Paper.row`).
* An *(absolute) invariant* is a polynomial with
  `f(x) = f(x⁽¹⁾) = ⋯ = f(x⁽ʰ⁾)`  (`Noether.Paper.IsAbsoluteInvariant`).
* The special invariants are
  `J_{μ₁…μₙ} = ∑_{k=1}^h (x₁⁽ᵏ⁾)^{μ₁} ⋯ (xₙ⁽ᵏ⁾)^{μₙ}`  (`Noether.Paper.J`).

**Theorem (§2).** *A complete system of invariants of the group is given by all invariants
`J_{μ₁…μₙ}` for which `μ₁ + ⋯ + μₙ ≤ h`, where `h` is the order of the group.*

"Complete system" means: these are invariants, and every invariant is a polynomial expression
(with coefficients in `K`) in them. There are finitely many of them, since the index set
`{μ : Fin n → ℕ // ∑ i, μ i ≤ h}` is finite.

The paper works over the complex numbers; its proof uses division by `h`, by `1, …, h`
(Newton's identities) and by multinomial coefficients, so we take `K` a field of
characteristic zero.

This file is self-contained: it does not use the group action from `Noether.Background`,
only explicit substitution, as in the paper.
-/

@[expose] public section

namespace Noether.Paper

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The row `(x⁽ᵏ⁾) = A_k(x)`: its `i`-th entry is `xᵢ⁽ᵏ⁾ = ∑_ν a⁽ᵏ⁾_{iν} x_ν`. -/
noncomputable def row (A : GL (Fin n) K) (i : Fin n) : MvPolynomial (Fin n) K :=
  ∑ ν, C ((A : Matrix (Fin n) (Fin n) K) i ν) * X ν

variable (G : Subgroup (GL (Fin n) K)) [Fintype G]

/-- `f` is an absolute invariant of `G`: `f(x) = f(x⁽ᵏ⁾)` for every `A_k ∈ G`. -/
def IsAbsoluteInvariant (f : MvPolynomial (Fin n) K) : Prop :=
  ∀ A ∈ G, aeval (row A) f = f

/-- The special invariant `J_{μ₁…μₙ} = ∑_{k=1}^h (x₁⁽ᵏ⁾)^{μ₁} ⋯ (xₙ⁽ᵏ⁾)^{μₙ}`. -/
noncomputable def J (μ : Fin n → ℕ) : MvPolynomial (Fin n) K :=
  ∑ A : G, ∏ i, row (A : GL (Fin n) K) i ^ μ i

/-- **Noether's theorem, paper version (§2).** The `J_μ` with `μ₁ + ⋯ + μₙ ≤ h` form a
complete system of invariants: each of them is an invariant, and every invariant is a
polynomial expression in them. -/
def Statement : Prop :=
  (∀ μ : Fin n → ℕ, IsAbsoluteInvariant G (J G μ)) ∧
  ∀ f : MvPolynomial (Fin n) K, IsAbsoluteInvariant G f →
    ∃ P : MvPolynomial {μ : Fin n → ℕ // ∑ i, μ i ≤ Fintype.card G} K,
      f = aeval (fun μ => J G μ.1) P

theorem noether_paper : Statement G := by
  sorry

end Noether.Paper
