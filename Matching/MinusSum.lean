module

public import Matching.MinusDefect
public import Matching.MinusRoots
import Mathlib.Tactic

/-!
# Averaging both sides of the null vector estimate
-/

@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix

namespace BipartiteRank.Fourier
variable {n h : ℕ} {z : ℂ}

theorem cut_sum (hp : (n+1).Prime) (i j : Fin n) :
    ∑ z ∈ primitiveRoots (n+1) ℂ, (cut n z j i).re = -1 := by
  let u := Complex.exp (2 * Real.pi * Complex.I / (↑(n+1 : ℕ) : ℂ))
  have hu : IsPrimitiveRoot u (n+1) := Complex.isPrimitiveRoot_exp _ hp.ne_zero
  have hv := nonzero_frequency hp (nonzero_frequency hp hu i) j
  have zero := congrArg Complex.re (geometric hv.pow_eq_one (hv.ne_one hp.one_lt))
  have eq (a : Fin (n+1)) :
      ((u^(i.val+1))^(j.val+1))^a.val = cut n (u^a.val) j i := by
    simp only [cut,of_apply,← pow_mul]
    congr 1
    ring
  rw [Complex.re_sum] at zero
  simp only [eq,Complex.zero_re] at zero
  rw [sum_roots hp hu (fun v => (cut n v j i).re)] at zero
  have he : (cut n 1 j i).re = 1 := by simp [cut]
  linarith

theorem cut_moment (hp : (n+1).Prime) (i : Fin n) (s : Finset (Fin n))
    (hsize : #s ≤ h) :
    ∑ z ∈ primitiveRoots (n+1) ℂ, ‖∑ j ∈ s, cut n z j i‖^2 ≤ (n:ℝ)*h := by
  have he (u : ℂ) (hu : u ∈ primitiveRoots (n+1) ℂ) :
      ‖∑ j ∈ s, cut n u j i‖^2 = ‖∑ j ∈ s, (u^(i.val+1))^j.val‖^2 := by
    have hq : ∑ j ∈ s, cut n u j i = u^(i.val+1) * ∑ j ∈ s, (u^(i.val+1))^j.val := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [cut,of_apply,← pow_mul,← pow_add]
      congr 1
      ring
    rw [hq,norm_mul,norm_pow,((mem_primitiveRoots hp.pos).mp hu).norm'_eq_one hp.ne_zero,
      one_pow,one_mul]
  rw [sum_congr rfl he,moment_sum hp]
  rcases Nat.eq_zero_or_pos s.card with hs | hs
  · simp [hs]; positivity
  have h1 : (1:ℝ) ≤ s.card := by exact_mod_cast hs
  have h2 : (s.card:ℝ) ≤ h := by exact_mod_cast hsize
  nlinarith

variable (E : Fin n → Fin n → Prop) [DecidableRel E]

theorem left_sum (hp : (n+1).Prime) (hc : ∀ j, (missing E j).card ≤ h) :
    ∑ z ∈ primitiveRoots (n+1) ℂ, leftCost E z ≤ (n:ℝ)*(n*h) := by
  have eq (j : Fin n) (u : ℂ) :
      (blank E u *ᵥ 1) j = ∑ i ∈ missing E j, cut n u i j := by
    simp [blank,cut,missing,mulVec,dotProduct,sum_filter,ite_not,mul_comm]
  simp only [leftCost,energy,eq]
  rw [sum_comm]
  exact (sum_le_sum (fun j _ => cut_moment hp j _ (hc j))).trans (by simp)

theorem right_sum (hp : (n+1).Prime)
    (hr : ∀ i, (univ.filter fun j => ¬E i j).card ≤ h) :
    ∑ z ∈ primitiveRoots (n+1) ℂ, rightCost E z ≤ (n:ℝ)*(n*h) := by
  have eq (i : Fin n) (u : ℂ) :
      ((blank E u)ᵀ *ᵥ 1) i = ∑ j ∈ univ.filter (fun j => ¬E i j), cut n u j i := by
    simp [blank,mulVec,dotProduct,sum_filter,ite_not]
  simp only [rightCost,energy,eq]
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => cut_moment hp i _ (hr i))).trans (by simp)

theorem total_sum (hp : (n+1).Prime)
    (hr : ∀ i, (univ.filter fun j => ¬E i j).card ≤ h) :
    -((n:ℝ)*h) ≤ ∑ z ∈ primitiveRoots (n+1) ℂ, (totalBlank E z).re := by
  simp only [totalBlank,Complex.re_sum]
  rw [sum_comm]
  have f (i : Fin n) :
      -(h:ℝ) ≤ ∑ z ∈ primitiveRoots (n+1) ℂ, ∑ j, (blank E z j i).re := by
    rw [sum_comm]
    have u (j : Fin n) : (∑ z ∈ primitiveRoots (n+1) ℂ, (blank E z j i).re)
        = -(if ¬E i j then (1:ℝ) else 0) := by
      by_cases hij : E i j
      · simp [blank,hij]
      simpa [blank,hij] using cut_sum hp i j
    simp only [u, sum_neg_distrib, sum_boole]
    exact neg_le_neg (Nat.cast_le.mpr (hr i))
  simpa using sum_le_sum (s:=univ) (fun i _ => f i)

theorem exists_cut (hp : (n+1).Prime)
    (hr : ∀ i, (univ.filter fun j => ¬E i j).card ≤ h)
    (hc : ∀ j, (missing E j).card ≤ h) (hsize : 4*h^2 < n) :
    ∃ u : ℂ, IsPrimitiveRoot u (n+1) ∧ (masked E u).det ≠ 0 := by
  by_contra! he
  have H := sum_le_sum (s:=primitiveRoots (n+1) ℂ) fun z hz =>
    cost_one E hp ((mem_primitiveRoots hp.pos).mp hz) hr hc hsize
      (he z ((mem_primitiveRoots hp.pos).mp hz))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,
    sum_const,sum_const,card_roots hp,nsmul_eq_mul,nsmul_eq_mul] at H
  have U := H.trans (add_le_add (left_sum E hp hc) (right_sum E hp hr))
  have L := mul_le_mul_of_nonneg_left (total_sum E hp hr) (by positivity : 0 ≤ 2*(h:ℝ))
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh : 4*(h:ℝ)^2 < n := by exact_mod_cast hsize
  nlinarith only [U,L,mul_lt_mul_of_pos_left hh pn]

end BipartiteRank.Fourier
