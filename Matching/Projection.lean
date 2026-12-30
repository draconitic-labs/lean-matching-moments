module

public import Matching.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A finite interpolation certificate

The unknowns are coefficient lists for one column of a right multiplier.
Only a consecutive interval of coefficients in each output row is tested.
A top coefficient calculation gives the signed moment bound.
-/

@[expose] public section
noncomputable section
open Finset PowerSeries

namespace BipartiteRank.Projection

variable {K : Type*} [CommRing K] {n D a b : ℕ}

/-- A degree bound with a prescribed coefficient at the bound, modulo degree D+1. -/
def Top (D a : ℕ) (f : PowerSeries K) (u : K) : Prop :=
  ∀ r, a ≤ r → r ≤ D → coeff r f = if r = a then u else 0

theorem Top.mul {f g : PowerSeries K} {u v : K} (h : Top D a f u) (q : Top D b g v) :
    Top D (a+b) (f*g) (u*v) := by
  intro r har hD
  rw [coeff_mul]
  have other : ∀ p ∈ antidiagonal r, p ≠ (a,b) → coeff p.1 f * coeff p.2 g = 0 := by
    rintro ⟨i,j⟩ hm hn
    have e : i+j=r := mem_antidiagonal.mp hm
    have k : i ≠ a ∨ j ≠ b := by exact not_and_or.mp (fun t ↦ hn (Prod.ext t.1 t.2))
    change coeff i f * coeff j g = 0
    by_cases hi : a < i
    · rw [h i hi.le (by omega), ite_eq_right hi.ne', zero_mul]
    have hj : b < j := by omega
    rw [q j hj.le (by omega), ite_eq_right hj.ne', mul_zero]
  split
  next e =>
    subst r
    rw [sum_eq_single_of_mem (a,b) (mem_antidiagonal.mpr rfl) other]
    simp only [h a le_rfl (by omega), q b le_rfl (by omega), ite_true]
  next ne =>
    refine sum_eq_zero fun p hp ↦ other p hp ?_
    rintro rfl
    exact ne (mem_antidiagonal.mp hp).symm

theorem top_prod {ι : Type*} (s : Finset ι) (d : ι → ℕ) (f : ι → PowerSeries K)
    (u : ι → K) (h : ∀ i, Top D (d i) (f i) (u i)) :
    Top D (∑ i ∈ s, d i) (∏ i ∈ s, f i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Top]; intros; rfl
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    exact (h i).mul ih

theorem top_det (d : Fin n → ℕ) (s : ∑ i, d i = D)
    (A : Matrix (Fin n) (Fin n) (PowerSeries K)) (B : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, Top D (d i) (A i j) (B i j)) :
    coeff D A.det = B.det := by
  rw [← Matrix.det_transpose, ← Matrix.det_transpose B, Matrix.det_apply',
    Matrix.det_apply', map_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.transpose_apply, coeff_intCast_mul]
  have hp := top_prod univ d (fun i ↦ A i (σ i)) (fun i ↦ B i (σ i)) (fun i ↦ h i (σ i))
  rw [s] at hp
  rw [hp D le_rfl le_rfl, ite_eq_left rfl]

/-- A right multiplier which realizes a nonsingular matrix of top coefficients
forces a nonzero determinant coefficient of the original matrix. -/
theorem some_coeff [Nontrivial K] (d : Fin n → ℕ) (s : ∑ i, d i = D)
    (A C : Matrix (Fin n) (Fin n) (PowerSeries K))
    (h : ∀ i j, Top D (d i) ((A*C) i j) ((1 : Matrix (Fin n) (Fin n) K) i j)) :
    ∃ m ≤ D, coeff m A.det ≠ 0 := by
  by_contra! hn
  have z := top_det d s (A*C) 1 h
  rw [Matrix.det_one, Matrix.det_mul, coeff_mul] at z
  exact zero_ne_one ((sum_eq_zero (fun p hp ↦ mul_eq_zero_of_left
    (hn p.1 (by have ha := mem_antidiagonal.mp hp; omega)) _)).symm.trans z)

variable (E : Fin n → Fin n → Prop) [DecidableRel E]
variable [Algebra ℚ K]

def matrix (x y : K) : Matrix (Fin n) (Fin n) (PowerSeries K) :=
  Matrix.of fun i j ↦ if E i j then rescale (x^i.val * y^j.val) (exp K) else 0

theorem exp_prod {ι : Type*} (s : Finset ι) (u : ι → K) :
    (∏ i ∈ s, rescale (u i) (exp K)) = rescale (∑ i ∈ s, u i) (exp K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, exp_mul_exp_eq_exp_add]

theorem moment (x y : K) (m : ℕ) (h : g E m = 0) :
    coeff m (matrix E x y).det = 0 := by
  let u : Fin 2 → K := fun i ↦ if i = 0 then x else y
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom K) u
  have eq : coeff m (matrix E x y).det = ev (g E m) * algebraMap ℚ K (1 / (m.factorial : ℚ)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply', map_sum, g, matchings, map_sum, sum_mul,
      sum_filter]
    refine sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.transpose_apply, matrix, Matrix.of_apply]
    by_cases hm : IsPerfectMatching E σ
    · simp only [ite_eq_left hm, ite_eq_left (hm _), zsmul_eq_mul]
      rw [exp_prod, coeff_intCast_mul, coeff_rescale, coeff_exp]
      simp only [f,ev,map_sum,map_mul,map_intCast,map_pow,MvPolynomial.eval₂Hom_X',
        show u 0 = x by rfl,show u 1 = y by rfl,mul_assoc]
    · rw [ite_eq_right hm]
      unfold IsPerfectMatching at hm
      push Not at hm
      obtain ⟨i,hi⟩ := hm
      rw [prod_eq_zero (mem_univ i) (by simp [hi]),mul_zero,map_zero]
  rw [eq,h,map_zero,zero_mul]

/-- The m-th coefficient after multiplying the exponential matrix by a column.
Only the first m+1 values of each input sequence matter. -/
def entry (x y : K) (w : Fin n → ℕ → K) (i : Fin n) (m : ℕ) : K :=
  ∑ j, if E i j then ∑ p ∈ antidiagonal m,
    ((x^i.val * y^j.val)^p.1 * algebraMap ℚ K (1 / (p.1.factorial : ℚ))) * w j p.2 else 0

theorem entry_eq (x y : K) (w : Fin n → Fin n → ℕ → K) (i j : Fin n) (m : ℕ) :
    coeff m ((matrix E x y * Matrix.of fun r c ↦ mk (w r c)) i j) =
      entry E x y (fun r ↦ w r j) i m := by
  rw [Matrix.mul_apply, map_sum, entry]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases he : E i k
  · simp only [matrix, Matrix.of_apply, ite_eq_left he, coeff_mul, coeff_rescale, coeff_exp, coeff_mk]
  · simp [matrix,he]

/-- Rectangular interpolation. Success for the indicated n right hand sides
is sufficient, even if the full system is singular. -/
theorem rank_of_interpolation [Nontrivial K] (x y : K) (d : Fin n → ℕ)
    (s : ∑ i, d i = D)
    (h : ∀ j, ∃ w : Fin n → ℕ → K, ∀ i m, d i ≤ m → m ≤ D →
      entry E x y w i m = if m = d i then (1 : Matrix (Fin n) (Fin n) K) i j else 0) :
    rank E ≤ (D : ℕ∞) := by
  choose w hw using h
  let C : Matrix (Fin n) (Fin n) (PowerSeries K) := Matrix.of fun r c ↦ mk (w c r)
  have ht : ∀ i j, Top D (d i) ((matrix E x y*C) i j) ((1 : Matrix (Fin n) (Fin n) K) i j) := by
    intro i j m hm hk
    exact (entry_eq E x y (fun r c ↦ w c r) i j m).trans (hw j i m hm hk)
  obtain ⟨m,hD,ne⟩ := some_coeff d s _ C ht
  exact rank_le_of_ne E hD (fun hz ↦ ne (moment E x y m hz))

end BipartiteRank.Projection
