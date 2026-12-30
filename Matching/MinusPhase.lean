module

public import Matching.Mask
public import Matching.Energy
import Mathlib.Tactic

/-!
# Fourier transform on the nonzero indices

The omitted coordinate is the sum of the input. Translating the
indices of the challenge changes the kernel by diagonal unit factors.
-/

@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix ComplexConjugate

namespace BipartiteRank.Fourier
variable {n h : ℕ} {z : ℂ}

/-- The full Fourier matrix with the trivial row and column removed. -/
def cut (n : ℕ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  .of fun j i => z^((i.val+1)*(j.val+1))

theorem energy_cut (hz : IsPrimitiveRoot z (n+1)) (v : Fin n → ℂ) :
    ‖∑ i, v i‖^2 + energy (cut n z *ᵥ v) = ((n:ℝ)+1)*energy v := by
  let u : Fin (n+1) → ℂ := Fin.cons 0 v
  have h := energy_frame hz u
  have eu : energy u = energy v := by
    unfold energy
    rw [Fin.sum_univ_succ]
    simp [u]
  have a : (frame (n+1) z *ᵥ u) 0 = ∑ i, v i := by
    rw [mulVec,dotProduct,Fin.sum_univ_succ]
    simp [u,frame]
  have b (j : Fin n) : (frame (n+1) z *ᵥ u) j.succ = (cut n z *ᵥ v) j := by
    simp only [mulVec,dotProduct]
    rw [Fin.sum_univ_succ]
    simp [u,frame,cut]
  rw [eu,Nat.cast_add,Nat.cast_one] at h
  rw [energy, Fin.sum_univ_succ, a] at h
  simpa only [b,energy] using h

theorem phase_sum (hp : (n+1).Prime) (hz : IsPrimitiveRoot z (n+1)) (i : Fin n) :
    ∑ j, cut n z j i = -1 := by
  have h : IsPrimitiveRoot (z^(i.val+1)) (n+1) := by
    apply (hz.pow_iff_coprime hp.pos _).mpr
    have h' : Nat.Coprime (n+1) (i.val+1) :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    exact h'.symm
  have l := geometric h.pow_eq_one (h.ne_one hp.one_lt)
  rw [Fin.sum_univ_succ] at l
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, ← pow_mul] at l
  simp only [cut,of_apply]
  exact eq_neg_of_add_eq_zero_right l

theorem norm_cut (hz : IsPrimitiveRoot z (n+1)) (j i : Fin n) : ‖cut n z j i‖ = 1 := by
  simp [cut,hz.norm'_eq_one (Nat.succ_ne_zero _)]

variable (E : Fin n → Fin n → Prop) [DecidableRel E]

def blank (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  .of fun j i => if E i j then 0 else cut n z j i

theorem shifted_kernel (hz : IsPrimitiveRoot z (n+1)) (hd : (masked E z).det = 0) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ cut n z *ᵥ v = blank E z *ᵥ v := by
  obtain ⟨u,un,h⟩ := exists_mulVec_eq_zero_iff.mpr hd
  let v (i : Fin n) := conj (z^i.val) * u i
  have ev (i : Fin n) : z^i.val * v i = u i := by
    unfold v
    rw [← mul_assoc,Complex.mul_conj',norm_pow,hz.norm'_eq_one (Nat.succ_ne_zero _)]
    simp
  refine ⟨v,fun he => un (funext fun i => by rw [← ev,he]; simp),?_⟩
  ext j : 1
  have eq (i : Fin n) :
      cut n z j i * v i =
        blank E z j i * v i + z^(j.val+1)*(masked E z j i*u i) := by
    by_cases hx : E i j
    · simp only [blank,masked,of_apply,hx,ite_true,zero_mul,zero_add,cut,frame]
      rw [show (i.val+1)*(j.val+1) = (j.val+1)+i.val*j.val+i.val by ring,
        pow_add,pow_add,mul_assoc,ev,mul_assoc]
    · simp [blank,masked,hx]
  simp only [mulVec,dotProduct,eq,sum_add_distrib,← mul_sum]
  have hj : ∑ i, masked E z j i * u i = 0 := congrFun h j
  rw [hj,mul_zero,add_zero]

theorem blank_energy (hz : IsPrimitiveRoot z (n+1))
    (hr : ∀ i, (univ.filter fun j => ¬E i j).card ≤ h)
    (hc : ∀ j, (missing E j).card ≤ h) (v : Fin n → ℂ) :
    energy (blank E z *ᵥ v) ≤ (h:ℝ)^2 * energy v := by
  have row (j : Fin n) :
      ‖(blank E z *ᵥ v) j‖^2 ≤ (h:ℝ) * ∑ i ∈ missing E j, ‖v i‖^2 := by
    have hj : (blank E z *ᵥ v) j = ∑ i ∈ missing E j, cut n z j i * v i := by
      simp [blank,mulVec,dotProduct,missing,sum_filter,ite_mul,ite_not]
    rw [hj]
    have b := norm_sum_le (missing E j) (fun i => cut n z j i * v i)
    simp only [norm_mul,norm_cut hz,one_mul] at b
    refine (pow_le_pow_left₀ (by positivity) b 2).trans ?_
    have cs := sum_mul_sq_le_sq_mul_sq (missing E j) (fun _ => (1:ℝ)) (fun i => ‖v i‖)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
    exact cs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc j)) (by positivity))
  refine (sum_le_sum fun j _ => row j).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold missing energy
  simp only [sum_filter]
  rw [sum_comm, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr i)) (sq_nonneg _)

end BipartiteRank.Fourier
