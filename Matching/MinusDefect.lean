module

public import Matching.MinusPhase
import Mathlib.Tactic

/-!
# What a null vector would cost

Normalize a null vector to 1+w with sum w = 0. On the latter
subspace the nonzero-index Fourier transform scales squared length
by n+1. A missing-entry bound controls the displacement w.
-/

@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix

namespace BipartiteRank.Fourier
variable {n h : ℕ} {z : ℂ}

lemma energy_pos {v : Fin n → ℂ} (hv : v ≠ 0) : 0 < energy v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,pow_pos (norm_pos_iff.mpr hi) _⟩

lemma add_one_energy {w : Fin n → ℂ} (hw : ∑ i, w i = 0) :
    energy (1+w) = n + energy w := by
  have plus (u : ℂ) : ‖1+u‖^2 = (1+‖u‖^2)+2*u.re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,
      Complex.add_im,Complex.one_im]
    ring
  unfold energy
  simp only [Pi.add_apply, Pi.one_apply,plus,sum_add_distrib,← mul_sum,← Complex.re_sum,hw]
  simp

lemma energy_double (v w : Fin n → ℂ) :
    energy (v+w) ≤ 2 * (energy v + energy w) := by
  unfold energy
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  simp only [Pi.add_apply]
  exact (pow_le_pow_left₀ (by positivity) (norm_add_le (v i) (w i)) 2).trans
    (by nlinarith [sq_nonneg (‖v i‖-‖w i‖)])

variable (E : Fin n → Fin n → Prop) [DecidableRel E]

def leftCost (z : ℂ) := energy (blank E z *ᵥ 1)
def rightCost (z : ℂ) := energy ((blank E z)ᵀ *ᵥ 1)
def totalBlank (z : ℂ) := ∑ i, ∑ j, blank E z j i

theorem normalize (hz : IsPrimitiveRoot z (n+1))
    (hr : ∀ i, (univ.filter fun j => ¬E i j).card ≤ h)
    (hc : ∀ j, (missing E j).card ≤ h) (hsize : 4*h^2 < n)
    (hd : (masked E z).det = 0) :
    ∃ w : Fin n → ℂ, (∑ i, w i) = 0 ∧
      cut n z *ᵥ (1+w) = blank E z *ᵥ (1+w) := by
  obtain ⟨v,ne,he⟩ := shifted_kernel E hz hd
  have nv : (∑ i, v i) ≠ 0 := by
    intro h0
    have en := energy_cut hz v
    rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, he] at en
    have hb : (h:ℝ)^2 < (n:ℝ)+1 := by
      exact_mod_cast (show h^2 < n+1 by omega)
    exact (mul_lt_mul_of_pos_right hb (energy_pos ne)).not_ge
      (by rw [← en]; exact blank_energy E hz hr hc v)
  let c := (n:ℂ) / ∑ i, v i
  refine ⟨c • v - 1,?_,?_⟩
  · simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,sum_sub_distrib,← mul_sum]
    rw [show c * (∑ i, v i) = n from div_mul_cancel₀ _ nv]
    simp
  · rw [add_sub_cancel,mulVec_smul,mulVec_smul,he]

theorem defect (hz : IsPrimitiveRoot z (n+1))
    (hr : ∀ i, (univ.filter fun j => ¬E i j).card ≤ h)
    (hc : ∀ j, (missing E j).card ≤ h) (hsize : 4*h^2 < n)
    {w : Fin n → ℂ} (hw : ∑ i, w i = 0)
    (hm : cut n z *ᵥ (1+w) = blank E z *ᵥ (1+w)) :
    (n:ℝ)/2 + (h:ℝ)^2 * energy w ≤ leftCost E z := by
  have a := energy_cut hz (1+w)
  have e : ∑ i, (1+w) i = (n:ℂ) := by simp [sum_add_distrib,hw]
  rw [e,Complex.norm_natCast,add_one_energy hw,hm,mulVec_add] at a
  have b := energy_double (blank E z *ᵥ 1) (blank E z *ᵥ w)
  have g := blank_energy E hz hr hc w
  have hh : 4*(h:ℝ)^2 < n := by exact_mod_cast hsize
  have hw' : 0 ≤ energy w := sum_nonneg (fun _ _ => sq_nonneg _)
  unfold leftCost
  nlinarith [mul_le_mul_of_nonneg_right hh.le hw']

theorem cost_one (hp : (n+1).Prime) (hz : IsPrimitiveRoot z (n+1))
    (hr : ∀ i, (univ.filter fun j => ¬E i j).card ≤ h)
    (hc : ∀ j, (missing E j).card ≤ h) (hsize : 4*h^2 < n)
    (hd : (masked E z).det = 0) :
    2*(h:ℝ)*((n:ℝ)+(totalBlank E z).re) + n/2 ≤ leftCost E z + rightCost E z := by
  obtain ⟨w,hw,hm⟩ := normalize E hz hr hc hsize hd
  have b := defect E hz hr hc hsize hw hm
  let v := (blank E z)ᵀ *ᵥ (1 : Fin n → ℂ)
  have ev (i : Fin n) : v i = ∑ j, blank E z j i := by
    simp [v,mulVec,dotProduct]
  have ec : (∑ j, (cut n z *ᵥ (1+w)) j) = -(n:ℂ) := by
    simp only [mulVec,dotProduct]
    rw [sum_comm]
    simp [← sum_mul,phase_sum hp hz,sum_add_distrib,hw]
  have eb : (∑ j, (blank E z *ᵥ (1+w)) j) = totalBlank E z + ∑ i, v i * w i := by
    simp only [mulVec,dotProduct,totalBlank]
    rw [sum_comm]
    simp [← sum_mul,ev,mul_add,sum_add_distrib]
  have e : (n:ℂ) + totalBlank E z = -(∑ i, v i * w i) := by
    rw [hm,eb] at ec
    linear_combination ec
  have er : (n:ℝ)+(totalBlank E z).re ≤ ∑ i, ‖v i‖*‖w i‖ := by
    rw [← Complex.natCast_re, ← Complex.add_re,e]
    apply (Complex.re_le_norm _).trans
    rw [norm_neg]
    simpa only [norm_mul] using norm_sum_le univ (fun i => v i*w i)
  have a : 2*(h:ℝ)*((n:ℝ)+(totalBlank E z).re) ≤ rightCost E z + (h:ℝ)^2 * energy w := by
    refine (mul_le_mul_of_nonneg_left er (by positivity : 0 ≤ 2*(h:ℝ))).trans ?_
    change _ ≤ energy v + (h:ℝ)^2 * energy w
    unfold energy
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (‖v i‖ - h*‖w i‖)]
  linarith

end BipartiteRank.Fourier
