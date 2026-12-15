module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Noether.PowerSums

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

The statement does not use the group action from `Noether.Background`, only explicit
substitution, as in the paper.

## Proof (following the paper)

1. *The `J_μ` are invariants* (`Noether.Paper.isAbsoluteInvariant_J`): substituting `A_k(x)`
   into the row `(x⁽ˡ⁾)` gives the row of the product, and right multiplication by `A_k`
   permutes the group, so it permutes the summands of `J_μ`.
2. *Formula (1)*: an invariant satisfies `h ⋅ f(x) = ∑ₖ f(x⁽ᵏ⁾)`.
3. Writing `f = a + b x^μ + ⋯ + c x^ν`, this gives `h ⋅ f = h ⋅ a + b J_μ + ⋯ + c J_ν`
   (`Noether.sum_aeval_eq`), so every invariant is a linear combination of `J_μ`'s.
4. *Every `J_μ` is a polynomial in the `J_ν` with `|ν| ≤ h`* (`Noether.rowPowerSum_mem_adjoin`):
   `J_μ` is, up to the factor `|μ|!/μ!`, the coefficient of `u^μ` in the power sum
   `S_{|μ|} = ∑ₖ (u₁ x₁⁽ᵏ⁾ + ⋯ + uₙ xₙ⁽ᵏ⁾)^{|μ|}`, and `S_{|μ|}` is a polynomial in
   `S₁, …, S_h`, whose coefficients are the `J_ν` with `|ν| ≤ h` (up to numerical factors).

Steps 3 and 4 are general facts about "symmetric functions of rows" and are proved in
`Noether.PowerSums`, where `J_μ` appears as `Noether.rowPowerSum`.
-/

@[expose] public section

namespace Noether.Paper

open MvPolynomial Finset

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

omit [CharZero K] in
/-- Substituting `A(x)` into the `i`-th entry of the row `B(x)` gives the `i`-th entry of the
row `(BA)(x)`. -/
lemma aeval_row_row (A B : GL (Fin n) K) (i : Fin n) :
    aeval (row A) (row B i) = row (B * A) i := by
  simp only [row, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Units.val_mul,
    Matrix.mul_apply, mul_sum, sum_mul, ← mul_assoc]
  exact sum_comm

omit [CharZero K] in
/-- `J_μ` is the "power sum of the rows" `Noether.rowPowerSum` for the rows `x⁽ᵏ⁾`. -/
lemma J_eq_rowPowerSum (μ : Fin n → ℕ) :
    J G μ = rowPowerSum (fun A : G => row (A : GL (Fin n) K)) μ :=
  rfl

omit [CharZero K] in
/-- **Step 1.** Each `J_μ` is an absolute invariant: `J_μ(x⁽ˡ⁾) = ∑ₖ ∏ᵢ (xᵢ⁽ᵏˡ⁾)^{μᵢ} = J_μ(x)`,
since `A_k ↦ A_k A_l` permutes the group. -/
theorem isAbsoluteInvariant_J (μ : Fin n → ℕ) : IsAbsoluteInvariant G (J G μ) := by
  intro A hA
  simp only [J, map_sum, map_prod, map_pow, aeval_row_row]
  exact Equiv.sum_comp (Equiv.mulRight (⟨A, hA⟩ : G)) (fun B : G => ∏ i, row (B : GL (Fin n) K) i ^ μ i)

omit [CharZero K] in
/-- **Steps 2–3.** Formula (1) of the paper: for an invariant `f = ∑_μ c_μ x^μ`,
`h ⋅ f = ∑ₖ f(x⁽ᵏ⁾) = ∑_μ c_μ J_μ`. -/
theorem card_smul_eq_sum_J {f : MvPolynomial (Fin n) K} (hf : IsAbsoluteInvariant G f) :
    (Fintype.card G : K) • f = ∑ μ ∈ f.support, f.coeff μ • J G ⇑μ := by
  -- `h ⋅ f(x) = f(x⁽¹⁾) + ⋯ + f(x⁽ʰ⁾)`
  have h1 : (Fintype.card G : K) • f = ∑ A : G, aeval (row (A : GL (Fin n) K)) f := by
    rw [sum_congr rfl fun (A : G) _ => hf A A.prop, sum_const, card_univ, Nat.cast_smul_eq_nsmul]
  -- `f(x⁽ᵏ⁾) = a + b (x⁽ᵏ⁾)^μ + ⋯`; summing over `k` gives `h ⋅ a + b J_μ + ⋯`
  have h2 := sum_aeval_eq (fun A : G => row (A : GL (Fin n) K)) f
  exact h1.trans h2

/-- **Noether's theorem, paper version (§2).** -/
theorem noether_paper : Statement G := by
  refine ⟨isAbsoluteInvariant_J G, fun f hf => ?_⟩
  -- It suffices to show that `f` lies in the subalgebra generated by the `J_ν`, `|ν| ≤ h`.
  suffices hmem : f ∈ Algebra.adjoin K
      (Set.range fun μ : {μ : Fin n → ℕ // ∑ i, μ i ≤ Fintype.card G} => J G μ.1) by
    rw [Algebra.adjoin_range_eq_range_aeval] at hmem
    obtain ⟨P, hP⟩ := hmem
    exact ⟨P, hP.symm⟩
  -- Divide formula (1) by `h ≠ 0` (characteristic zero): `f = h⁻¹ ∑_μ c_μ J_μ`.
  have hh : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hf' : f = (Fintype.card G : K)⁻¹ • ∑ μ ∈ f.support, f.coeff μ • J G ⇑μ := by
    rw [← card_smul_eq_sum_J G hf, inv_smul_smul₀ hh]
  rw [hf']
  -- Each `J_μ` is a polynomial in the `J_ν` with `|ν| ≤ h` (step 4).
  exact Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun (μ : Fin n →₀ ℕ) _ => Subalgebra.smul_mem _
    (rowPowerSum_mem_adjoin (K := K) (fun A : G => row (A : GL (Fin n) K)) ⇑μ) _) _

end Noether.Paper

/-! ## Axioms used

Every theorem in this file should depend only on `propext`, `Classical.choice` and `Quot.sound` (no `sorryAx`). -/

#print axioms Noether.Paper.aeval_row_row
#print axioms Noether.Paper.J_eq_rowPowerSum
#print axioms Noether.Paper.isAbsoluteInvariant_J
#print axioms Noether.Paper.card_smul_eq_sum_J
#print axioms Noether.Paper.noether_paper
