module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-!
# Separating a short list of Taylor coefficients at several points

We only need the highest active coefficient at one point. After constructing
the usual product with prescribed zeros, take primitives to skip any initial
segment on which all the data vanish.
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Hermite

open Finset Polynomial
open scoped Polynomial

theorem primitive (q : ℚ[X]) :
    ∃ p : ℚ[X], p.derivative = q ∧ p.natDegree ≤ q.natDegree + 1 := by
  let p := ∑ j ∈ range (q.natDegree+1), C (q.coeff j / (j+1 : ℚ)) * X^(j+1)
  have h : p.derivative = q := by
    unfold p
    rw [map_sum]
    refine Eq.trans ?_ (as_sum_range_C_mul_X_pow q).symm
    apply sum_congr rfl
    intro j _
    rw [derivative_C_mul_X_pow, Nat.cast_succ, div_mul_cancel₀ _ (by positivity),
      Nat.add_sub_cancel]
  refine ⟨p,h,?_⟩
  have e := natDegree_derivative p
  rw [h] at e
  omega

theorem lift_coeff (r : ℕ) (q : ℚ[X]) :
    ∃ p : ℚ[X], p.natDegree ≤ q.natDegree + r ∧
      ∀ (x : ℚ) (i : ℕ), (taylor x p).coeff (r+i) ≠ 0 ↔ (taylor x q).coeff i ≠ 0 := by
  induction r with
  | zero => exact ⟨q, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨a,ha,e⟩ := ih
    obtain ⟨p,hp,b⟩ := primitive a
    refine ⟨p,by omega,?_⟩
    intro x i
    rw [← e, ← hp, taylor_derivative, coeff_derivative, show r.succ+i = r+i+1 by omega]
    exact (mul_ne_zero_iff_right (by positivity : ((r+i : ℕ) : ℚ) + 1 ≠ 0)).symm

variable {s : Finset ℚ} {w : ℚ → ℕ} {b : ℚ} {j d r : ℕ}

/-- A test which singles out the last coefficient at b after skipping r terms.
The other points can have different numbers of active coefficients. -/
theorem separate (hb : b ∈ s) (hj : w b = j+1) :
    ∃ p : ℚ[X], p.natDegree < r + ∑ x ∈ s, w x ∧
      (taylor b p).coeff (r+j) ≠ 0 ∧
      ∀ x ∈ s, ∀ i < w x, (taylor x p).coeff (r+i) ≠ 0 → x = b ∧ i = j := by
  let g : ℚ → ℚ[X] := fun x ↦ (X - C x)^w x
  let a := ∏ x ∈ s.erase b, g x
  let q : ℚ[X] := (X-C b)^j*a
  obtain ⟨p,deg,e⟩ := lift_coeff r q
  have H : (taylor b q) = X^j * taylor b a := by
    unfold q
    rw [taylor_mul, taylor_pow, taylor_X_sub_C]
  refine ⟨p,?_,?_,?_⟩
  · have ha : a.natDegree ≤ ∑ x ∈ s.erase b, w x := by
      apply le_trans (natDegree_prod_le (s := s.erase b) (f := g))
      simp [g, natDegree_pow]
    have hq := natDegree_mul_le (p := (X-C b)^j) (q := a)
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hq
    have eq := add_sum_erase s w hb
    change q.natDegree ≤ _ at hq
    omega
  · rw [e, H, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, taylor_coeff_zero]
    unfold a
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro x hx
    have := (mem_erase.mp hx).1.symm
    simp only [g, eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr this)
  · intro x hx i hi hn
    rw [e] at hn
    by_cases he : x = b
    · subst x
      rw [H, coeff_X_pow_mul'] at hn
      exact ⟨rfl, by split at hn <;> first | omega | contradiction⟩
    have hd : (X-C x)^w x ∣ q := dvd_mul_of_dvd_right
      (dvd_prod_of_mem g (mem_erase.mpr ⟨he,hx⟩)) _
    obtain ⟨m,hm⟩ := hd
    rw [hm, taylor_mul, taylor_pow, taylor_X_sub_C, coeff_X_pow_mul',
      ite_eq_right (Nat.not_le_of_lt hi)] at hn
    contradiction

end BipartiteRank.Hermite
