module

public import Matching.TwinTransform
import Mathlib.Tactic

/-!
# Bounding a pair of columns without assuming identical masks
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Twin

open Matrix Fourier
open scoped Matrix
variable {p : ℕ}

def weight (M : Dbl p ℂ) (j i : Fin p) : ℝ :=
  (‖M (.inl j) (.inl i)‖^2 + ‖M (.inl j) (.inr i)‖^2) +
  (‖M (.inr j) (.inl i)‖^2 + ‖M (.inr j) (.inr i)‖^2)

theorem real_bound (i : Fin p) :
    ‖s i‖^2 + ‖t i‖^2 + ‖s i‖^2 * ‖t i‖^2 + 1 ≤ 2 := by
  have e : t i = ((1-scale i:ℝ):ℂ) := by simp [t,s]
  have h := scale_mem i
  let x := scale i
  have g : (0:ℝ) ≤ x*(1-x) := mul_nonneg h.1 (sub_nonneg.mpr h.2)
  have a : x*(1-x) ≤ 2 := by nlinarith [sq_nonneg (x-1/2)]
  rw [e,s,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs]
  change x^2+(1-x)^2+x^2*(1-x)^2+1 ≤ 2
  nlinarith [mul_nonneg g (sub_nonneg.mpr a)]

theorem weight_bound (B C : Sq p ℂ) (j i : Fin p) (u : ℂ) (hu : ‖u‖ = 1)
    (hb : B j i = u ∨ B j i = 0) (hc : C j i = u ∨ C j i = 0) :
    weight (mixed B C) j i ≤ 2 := by
  obtain ⟨a,b,c,d⟩ := mixed_apply B C j i
  rw [weight,a,b,c,d]
  have e : u * s i + u * t i = u := by unfold t;ring
  have e' : u * t i + u * s i = u := by unfold t;ring
  rcases hb with h|h <;> rcases hc with k|k
  · rw [h,k,e,e'];norm_num [hu]
  · rw [h,k]
    simp only [zero_mul,add_zero,zero_sub,norm_neg,norm_mul,hu,one_mul,one_pow]
    apply le_trans _ (real_bound i)
    exact le_of_eq (by ring)
  · rw [h,k]
    simp only [zero_mul,zero_add,sub_zero,norm_mul,hu,one_mul,one_pow]
    apply le_trans _ (real_bound i)
    exact le_of_eq (by ring)
  · rw [h,k];norm_num

theorem norm_bound (hp : 0 < p) (M : Dbl p ℂ) (h : ∀ j i, weight M j i ≤ 2) :
    ‖M.det‖^2 ≤ (p:ℝ)^(p+p) := by
  let e : Sides p ≃ Fin (p+p) := finSumFinEquiv
  rw [←det_submatrix_equiv_self e.symm M]
  apply det_bound (by omega)
  have a : (∑ j, ∑ i, weight M j i) ≤ ((p+p:ℕ):ℝ) * p := by
    refine (sum_le_sum fun j _ => sum_le_sum fun i _ => h j i).trans ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]
    exact le_of_eq (by ring)
  rw [sum_comm]
  change ∑ i, ∑ j, ‖M (e.symm i) (e.symm j)‖^2 ≤ _
  rw [Equiv.sum_comp e.symm (fun i => ∑ j, ‖M i (e.symm j)‖^2)]
  have b (i : Sides p) : ∑ j, ‖M i (e.symm j)‖^2 = ∑ j, ‖M i j‖^2 :=
    Equiv.sum_comp e.symm (fun j => ‖M i j‖^2)
  simp_rw [b]
  simpa only [weight,Fintype.sum_sum_type,sum_add_distrib,add_assoc,add_comm,add_left_comm] using a

variable (E : Fin (p+p) → Fin (p+p) → Prop) [DecidableRel E]

theorem paired_bound {z : ℂ} (hz : ‖z‖ = 1) (j i : Fin p) :
    weight (test E z) j i ≤ 2 := by
  apply weight_bound _ _ j i (frame p z j i) (by simp [frame,hz])
  · by_cases h : first E i j <;> simp [masked,h]
  · by_cases h : second E i j <;> simp [masked,h]

theorem upper (hp : p.Prime) {z : ℂ} (hz : IsPrimitiveRoot z p) :
    ‖(test E z).det‖^2 ≤ (p:ℝ)^(p+p) :=
  norm_bound hp.pos _ (paired_bound E (hz.norm'_eq_one hp.ne_zero))

end BipartiteRank.Twin
