module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.Action.Subobjects

/-!
# Background: linear substitutions in polynomial rings

General-purpose definitions needed to *state* Noether's theorem that are not in Mathlib.

* `Noether.linearSubst A` : the `K`-algebra endomorphism of `K[x₁, …, xₙ]` sending
  `f(x)` to `f(A x)`, i.e. substituting `xᵢ ↦ ∑ⱼ Aᵢⱼ xⱼ`.
* The natural left action of `GL (Fin n) K` on `K[x₁, …, xₙ]` by `K`-algebra automorphisms,
  `g • f = f(g⁻¹ x)`. (The inverse is needed to get a *left* action, since
  `f ↦ f(A x)` composes contravariantly.)
-/

@[expose] public section

namespace Noether

open MvPolynomial

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Linear substitution: `linearSubst A f = f(A x)`, i.e. `xᵢ ↦ ∑ⱼ Aᵢⱼ xⱼ`. -/
noncomputable def linearSubst (A : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => ∑ j, C (A i j) * X j

@[simp]
lemma linearSubst_X (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    linearSubst A (X i) = ∑ j, C (A i j) * X j :=
  aeval_X _ _

@[simp]
lemma linearSubst_one : linearSubst (1 : Matrix (Fin n) (Fin n) K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [Matrix.one_apply]

/-- Substitution is contravariant: `f((B A) x)` is obtained by first substituting `B`,
then `A`. -/
lemma linearSubst_comp (A B : Matrix (Fin n) (Fin n) K) :
    (linearSubst A).comp (linearSubst B) = linearSubst (B * A) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, linearSubst_X, map_sum, map_mul, algHom_C,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, map_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  rfl

lemma linearSubst_linearSubst (A B : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) :
    linearSubst A (linearSubst B f) = linearSubst (B * A) f := by
  rw [← linearSubst_comp]; rfl

/-- The left action of `GL (Fin n) K` on `K[x₁, …, xₙ]`: `g • f = f(g⁻¹ x)`. -/
noncomputable instance instMulSemiringActionGL :
    MulSemiringAction (GL (Fin n) K) (MvPolynomial (Fin n) K) where
  smul g f := linearSubst ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) f
  one_smul f := by
    change linearSubst _ f = f
    simp
  mul_smul g h f := by
    change linearSubst _ f = linearSubst _ (linearSubst _ f)
    rw [linearSubst_linearSubst, mul_inv_rev, Units.val_mul]
  smul_zero g := map_zero _
  smul_add g := map_add _
  smul_one g := map_one _
  smul_mul g := map_mul _

lemma GL_smul_def (g : GL (Fin n) K) (f : MvPolynomial (Fin n) K) :
    g • f = linearSubst ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) f :=
  rfl

instance : SMulCommClass K (GL (Fin n) K) (MvPolynomial (Fin n) K) where
  smul_comm c _ f := (map_smul (linearSubst _) c f).symm

instance : SMulCommClass (GL (Fin n) K) K (MvPolynomial (Fin n) K) :=
  SMulCommClass.symm _ _ _

end Noether

/-! ## Axioms used

Every theorem in this file should depend only on `propext`, `Classical.choice` and `Quot.sound` (no `sorryAx`). -/

#print axioms Noether.linearSubst_X
#print axioms Noether.linearSubst_one
#print axioms Noether.linearSubst_comp
#print axioms Noether.linearSubst_linearSubst
#print axioms Noether.GL_smul_def
