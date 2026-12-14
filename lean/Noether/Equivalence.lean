module

public import Noether.PaperVersion
public import Noether.ModernVersion

/-!
# The paper statement and the modern statement are equivalent

Sketch (both directions use only that `G` is a finite group and that `|G|` is invertible in `K`):

* Paper ⇒ modern: each `J_μ` is an invariant of total degree `≤ |μ|`, and paper-invariance
  `f(A x) = f(x)` for all `A ∈ G` is the same as `g • f = f(g⁻¹ x) = f` for all `g ∈ G`,
  since `G` is closed under inverses.
* Modern ⇒ paper: an invariant `f` of degree `≤ h` equals its average `(1/h) ∑ₖ f(x⁽ᵏ⁾)`,
  which is a `K`-linear combination of the `J_μ` with `|μ| ≤ h`; and each `J_μ` is invariant
  because `G` is closed under multiplication.
-/

@[expose] public section

namespace Noether

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

theorem paper_iff_modern (G : Subgroup (GL (Fin n) K)) [Fintype G] :
    Paper.Statement G ↔ Modern.Statement G := by
  sorry

end Noether
