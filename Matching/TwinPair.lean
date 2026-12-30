module

public import Matching.TwinEnergy
import Mathlib.Tactic

/-!
# The contribution of one two-by-two block
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Twin

open Matrix Fourier
open scoped Matrix
variable {p : ℕ}

def mag (v : Sides p → ℂ) (i : Fin p) := ‖v (.inl i)‖^2 + ‖v (.inr i)‖^2

theorem mag_nonneg (v : Sides p → ℂ) (i : Fin p) : 0 ≤ mag v i :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

def pair (M : Dbl p ℂ) (v : Sides p → ℂ) (j : Sides p) (i : Fin p) :=
  M j (.inl i) * v (.inl i) + M j (.inr i) * v (.inr i)

theorem pair_sum (M : Dbl p ℂ) (v : Sides p → ℂ) (j : Sides p) :
    (M *ᵥ v) j = ∑ i, pair M v j i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,pair,sum_add_distrib]

theorem pair_sq (M : Dbl p ℂ) (v : Sides p → ℂ) (j : Sides p) (i : Fin p) :
    ‖pair M v j i‖^2 ≤ (‖M j (.inl i)‖^2 + ‖M j (.inr i)‖^2)*mag v i := by
  unfold pair mag
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul,norm_mul]
  nlinarith [sq_nonneg (‖M j (.inl i)‖ * ‖v (.inr i)‖ - ‖M j (.inr i)‖ * ‖v (.inl i)‖)]

theorem pair_bound (M : Dbl p ℂ) (v : Sides p → ℂ) (j i : Fin p)
    (h : weight M j i ≤ 2) :
    ‖pair M v (.inl j) i‖^2 + ‖pair M v (.inr j) i‖^2 ≤ 2 * mag v i := by
  have a := add_le_add (pair_sq M v (.inl j) i) (pair_sq M v (.inr j) i)
  rw [←add_mul] at a
  exact a.trans (mul_le_mul_of_nonneg_right h (mag_nonneg v i))

def uncut (p : ℕ) (z : ℂ) : Dbl p ℂ :=
  fromBlocks (frame p z) 0 0 (frame p z)

theorem uncut_energy {z : ℂ} (hz : IsPrimitiveRoot z p) (v : Sides p → ℂ) :
    (∑ j, mag (uncut p z *ᵥ v) j) = (p:ℝ) * ∑ i, mag v i := by
  let x : Fin p → ℂ := fun i => v (.inl i)
  let y : Fin p → ℂ := fun i => v (.inr i)
  have e (j : Fin p) : mag (uncut p z *ᵥ v) j =
      ‖(frame p z *ᵥ x) j‖^2 + ‖(frame p z *ᵥ y) j‖^2 := by
    simp [mag,uncut,mulVec,dotProduct,Fintype.sum_sum_type,x,y]
  simp only [e,sum_add_distrib]
  change energy (frame p z *ᵥ x) + energy (frame p z *ᵥ y) = _
  rw [energy_frame hz,energy_frame hz,←mul_add]
  simp [energy,mag,sum_add_distrib,x,y]

theorem loss_row {r : ℕ} (M : Dbl p ℂ) (v : Sides p → ℂ) (j : Sides p)
    (D : Finset (Fin p)) (hd : D.card ≤ r)
    (he : ∀ i, i ∉ D → pair M v j i = 0) :
    ‖(M *ᵥ v) j‖^2 ≤ (r:ℝ) * ∑ i ∈ D, ‖pair M v j i‖^2 := by
  rw [pair_sum,←sum_subset (subset_univ D) (fun i _ hi => he i hi)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have h := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) (fun i => ‖pair M v j i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity))

theorem loss_pair {r : ℕ} (M : Dbl p ℂ) (v : Sides p → ℂ) (j : Fin p)
    (D : Finset (Fin p)) (hd : D.card ≤ r)
    (ha : ∀ i, i ∉ D → pair M v (.inl j) i = 0)
    (hb : ∀ i, i ∉ D → pair M v (.inr j) i = 0)
    (hw : ∀ i, weight M j i ≤ 2) :
    mag (M *ᵥ v) j ≤ (2:ℝ)*r * ∑ i ∈ D, mag v i := by
  have e := add_le_add (loss_row M v _ D hd ha) (loss_row M v _ D hd hb)
  rw [←mul_add,←sum_add_distrib] at e
  refine e.trans ?_
  rw [mul_comm (2:ℝ),mul_assoc,Finset.mul_sum  _ _ (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sum_le_sum fun i _ => pair_bound M v j i (hw i)

end BipartiteRank.Twin
