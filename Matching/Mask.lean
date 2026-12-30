module

public import Matching.Frame
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Missing edges and the Fourier matrix

Columns of this matrix index the first part of the graph.
-/

@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace BipartiteRank.Fourier

variable {n r c : ℕ} {z : ℂ}
variable (E : Fin n → Fin n → Prop) [DecidableRel E]

def masked (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  .of fun j i => if E i j then frame n z j i else 0

def missing (j : Fin n) := univ.filter fun i => ¬E i j

theorem erased {v : Fin n → ℂ} (hv : masked E z *ᵥ v = 0) (j : Fin n) :
    (frame n z *ᵥ v) j = ∑ i ∈ missing E j, frame n z j i * v i := by
  have e := congrFun hv j
  change (∑ i, (if E i j then frame n z j i else 0) * v i) = 0 at e
  simp only [ite_mul,zero_mul,←sum_filter] at e
  have h := sum_filter_add_sum_filter_not univ (fun i => E i j)
    (fun i => frame n z j i * v i)
  rw [e,zero_add] at h
  exact h.symm

theorem erased_row (hz : IsPrimitiveRoot z n)
    {v : Fin n → ℂ} (hv : masked E z *ᵥ v = 0) (j : Fin n) (hc : (missing E j).card ≤ c) :
    ‖(frame n z *ᵥ v) j‖^2 ≤ c * ∑ i ∈ missing E j, ‖v i‖^2 := by
  have hn : n ≠ 0 := by have := j.isLt; omega
  rw [erased E hv]
  have b := norm_sum_le (missing E j) (fun i => frame n z j i * v i)
  simp only [frame,of_apply,norm_mul,norm_pow,hz.norm'_eq_one hn,one_pow,one_mul] at b
  refine (pow_le_pow_left₀ (by positivity) b 2).trans ?_
  have cs := sum_mul_sq_le_sq_mul_sq (missing E j) (fun _ => (1:ℝ)) (fun i => ‖v i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  exact cs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))

theorem erased_energy (hz : IsPrimitiveRoot z n)
    (hr : ∀ i, (univ.filter fun j => ¬E i j).card ≤ r)
    (hc : ∀ j, (missing E j).card ≤ c)
    {v : Fin n → ℂ} (hv : masked E z *ᵥ v = 0) :
    (n:ℝ)*energy v ≤ (r:ℝ)*c*energy v := by
  rw [←energy_frame hz v,energy]
  refine (sum_le_sum fun j _ => erased_row E hz hv j (hc j)).trans ?_
  rw [←mul_sum, mul_comm (r:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold missing energy
  simp only [sum_filter]
  rw [sum_comm, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←sum_filter, sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr i)) (sq_nonneg _)

theorem nonsingular (hz : IsPrimitiveRoot z n)
    (hr : ∀ i, (univ.filter fun j => ¬E i j).card ≤ r)
    (hc : ∀ j, (missing E j).card ≤ c)
    (h : r*c < n) : (masked E z).det ≠ 0 := by
  intro e
  obtain ⟨v,hv,k⟩ := exists_mulVec_eq_zero_iff.mpr e
  have he : 0 < energy v := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    change v i ≠ 0 at hi
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,pow_pos (norm_pos_iff.mpr hi) _⟩
  have h' : (r:ℝ)*c < n := by exact_mod_cast h
  exact (mul_lt_mul_of_pos_right h' he).not_ge (erased_energy E hz hr hc k)

end BipartiteRank.Fourier
