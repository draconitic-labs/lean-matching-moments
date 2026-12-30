module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Testing the multiplicity at one by the primitive roots of unity

For integral P, the product over the primitive p-th roots is an integer.
If (X - 1)^k divides P then this integer is a multiple of p^k.
-/

@[expose] public section
noncomputable section
open Polynomial Finset

namespace BipartiteRank.Fourier

variable {p k : ℕ}

theorem resultant_value (hp : p.Prime) (P : ℤ[X]) (m : ℕ) (hm : P.natDegree ≤ m) :
    (↑(resultant (cyclotomic p ℤ) P (cyclotomic p ℤ).natDegree m) : ℂ) =
      ∏ z ∈ primitiveRoots p ℂ, P.eval₂ (Int.castRingHom ℂ) z := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let φ := Int.castRingHom ℂ
  have e : ((cyclotomic p ℤ).map φ).natDegree = (cyclotomic p ℤ).natDegree :=
    by rw [map_cyclotomic,natDegree_cyclotomic,natDegree_cyclotomic]
  have hC : (P.map φ).natDegree ≤ m := natDegree_map_le.trans hm
  change φ _ = _
  rw [← resultant_map_map, ← e, map_cyclotomic,
    resultant_eq_prod_eval _ _ _ hC (IsAlgClosed.splits _),
    (cyclotomic.monic p ℂ).leadingCoeff, one_pow, one_mul,
    cyclotomic.roots_eq_primitiveRoots_val]
  change (∏ z ∈ primitiveRoots p ℂ, (P.map φ).eval z) = _
  simp only [eval_map,φ]

theorem product_factor (hp : p.Prime) {P : ℤ[X]} (h : (X-1)^k ∣ P) :
    ∃ a : ℤ, (∏ z ∈ primitiveRoots p ℂ, P.eval₂ (Int.castRingHom ℂ) z) =
      (p:ℂ)^k * a := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q,rfl⟩ := h
  let f := cyclotomic p ℤ
  let u := (X - C (1:ℤ))^k
  let v := resultant f Q f.natDegree Q.natDegree
  refine ⟨(-1)^(f.natDegree*k) * v,?_⟩
  rw [← C_1]
  rw [←resultant_value hp _ (u.natDegree + Q.natDegree) natDegree_mul_le]
  rw [resultant_mul_right _ _ _ _ le_rfl]
  have e : u.natDegree = k := by unfold u; rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  change (↑(resultant f u f.natDegree u.natDegree * v) : ℂ) = _
  rw [e]
  unfold u
  rw [resultant_X_sub_C_pow_right _ _ _ _ le_rfl]
  dsimp only [f]
  rw [eval_one_cyclotomic_prime]
  push_cast
  ring

theorem detect (hp : p.Prime) (P : ℤ[X]) (t : ℝ)
    (hne : ∀ z : ℂ, IsPrimitiveRoot z p → P.eval₂ (Int.castRingHom ℂ) z ≠ 0)
    (he : ∀ z : ℂ, IsPrimitiveRoot z p → ‖P.eval₂ (Int.castRingHom ℂ) z‖^2 ≤ t)
    (ht : t^(p-1) < ((p:ℝ)^k)^2) : ¬ (X-1)^k ∣ P := by
  intro h
  let F := fun z => P.eval₂ (Int.castRingHom ℂ) z
  let S := primitiveRoots p ℂ
  have ne : ∏ z ∈ S, F z ≠ 0 :=
    prod_ne_zero_iff.mpr fun z hz => hne z ((mem_primitiveRoots hp.pos).mp hz)
  obtain ⟨a,ha⟩ := product_factor hp h
  change (∏ z ∈ S, F z) = _ at ha
  have hapos : a ≠ 0 := fun g => ne (by rw [ha,g];simp)
  have hnorm : 1 ≤ ‖(a:ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast (Int.one_le_abs hapos)
  have lower : (p:ℝ)^k ≤ ‖∏ z ∈ S, F z‖ := by
    rw [ha,norm_mul,norm_pow,Complex.norm_natCast]
    exact le_mul_of_one_le_right (by positivity) hnorm
  have cs : S.card = p-1 := (Complex.card_primitiveRoots p).trans (Nat.totient_prime hp)
  apply ht.not_ge
  calc
    _ ≤ ‖∏ z ∈ S, F z‖^2 := pow_le_pow_left₀ (by positivity) lower _
    _ = ∏ z ∈ S, ‖F z‖^2 := by rw [norm_prod,prod_pow]
    _ ≤ ∏ _ ∈ S, t := prod_le_prod₀ (fun _ _ => by positivity)
      fun z hz => he z ((mem_primitiveRoots hp.pos).mp hz)
    _ = _ := by rw [prod_const,cs]

end BipartiteRank.Fourier
