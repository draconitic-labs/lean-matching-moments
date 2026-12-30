module

public import Matching.TwinPair
import Mathlib.Tactic

/-!
# Nonsingularity for dense repeated rows
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Twin

open Matrix Fourier
open scoped Matrix
variable {p : ℕ}

variable (E : Fin (p+p) → Fin (p+p) → Prop) [DecidableRel E]
variable {r c : ℕ}

abbrev absent (i j : Fin (p+p)) := ¬ E i j

abbrev common (i j : Fin p) := first E i j ∧ second E i j

def gaps (j : Fin p) := univ.filter fun i => ¬common E i j

theorem total (z : ℂ) : test E z + test (absent E) z = uncut p z := by
  ext j i
  rcases j with j|j <;> rcases i with i|i
  all_goals
    obtain ⟨a,b,c,d⟩ := mixed_apply (masked (first E) z) (masked (second E) z) j i
    obtain ⟨a',b',c',d'⟩ := mixed_apply (masked (first (absent E)) z)
      (masked (second (absent E)) z) j i
    simp only [test,uncut,Matrix.add_apply,a,b,c,d,a',b',c',d',fromBlocks_apply₁₁,
      fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂]
    by_cases h : first E i j <;> by_cases k : second E i j
    all_goals
      simp [masked,first,second,absent] at h k ⊢
      simp [h,k,t]
  all_goals ring

theorem on_common (v : Sides p → ℂ) (z : ℂ) (j i : Fin p) (h : i ∉ gaps E j) :
    pair (test (absent E) z) v (.inl j) i = 0 ∧
      pair (test (absent E) z) v (.inr j) i = 0 := by
  have hk : common E i j := by simpa [gaps] using h
  obtain ⟨a,b,c,d⟩ := mixed_apply (masked (first (absent E)) z)
    (masked (second (absent E)) z) j i
  have h₁ : ¬first (absent E) i j := fun k => k hk.1
  have h₂ : ¬second (absent E) i j := fun k => k hk.2
  simp only [pair,test,a,b,c,d]
  simp only [masked,of_apply,ite_eq_right h₁,ite_eq_right h₂]
  simp

theorem missing_bound (v : Sides p → ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (hr : ∀ i, (univ.filter fun j => ¬common E i j).card ≤ r)
    (hc : ∀ j, (gaps E j).card ≤ c) :
    (∑ j, mag (test (absent E) z *ᵥ v) j) ≤ (2:ℝ)*c*r * ∑ i, mag v i := by
  have e (j : Fin p) := loss_pair (test (absent E) z) v j (gaps E j) (hc j)
    (fun i hi => (on_common E v z j i hi).1) (fun i hi => (on_common E v z j i hi).2)
    (paired_bound (absent E) hz j)
  refine (sum_le_sum fun j _ => e j).trans ?_
  rw [←mul_sum,mul_assoc ((2:ℝ)*c)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [gaps,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr i)) (mag_nonneg v i)

theorem nonsingular (hp : p.Prime) {z : ℂ} (hz : IsPrimitiveRoot z p)
    (hr : ∀ i, (univ.filter fun j => ¬common E i j).card ≤ r)
    (hc : ∀ j, (gaps E j).card ≤ c)
    (h : 2*r*c < p) : (test E z).det ≠ 0 := by
  intro e
  obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr e
  have en : 0 < ∑ i, mag v i := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    change v i ≠ 0 at hi
    refine sum_pos' (fun i _ => mag_nonneg v i) ?_
    rcases i with i|i
    · exact ⟨i,mem_univ _,add_pos_of_pos_of_nonneg
        (pow_pos (norm_pos_iff.mpr hi) _) (sq_nonneg _)⟩
    · exact ⟨i,mem_univ _,add_pos_of_nonneg_of_pos
        (sq_nonneg _) (pow_pos (norm_pos_iff.mpr hi) _)⟩
  have lower := uncut_energy hz v
  rw [←total E,add_mulVec,he,zero_add] at lower
  have lt : (2:ℝ)*c*r < p := by
    exact_mod_cast (show 2*c*r < p by rwa [Nat.mul_right_comm])
  apply (mul_lt_mul_of_pos_right lt en).not_ge
  rw [←lower]
  exact missing_bound E v (hz.norm'_eq_one hp.ne_zero) hr hc

end BipartiteRank.Twin
