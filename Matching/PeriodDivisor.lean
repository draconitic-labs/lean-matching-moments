module

public import Matching.PeriodBlocks
public import Matching.Fourier
public import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

/-!
# The multiplicity removed at one
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Period

variable {R : Type*} [CommRing R]

open Polynomial Matrix Fourier
variable {p k n t : ℕ}

def portion (p h : ℕ) : ℤ[X] :=
  (X^p)^h * ∑ i ∈ range (p*(h+1)), X^i

theorem portion_mul (p h : ℕ) :
    (X-1) * portion p h = (X^p)^h * ((X^p)^(h+1) - 1) := by
  unfold portion
  rw [mul_left_comm, mul_geom_sum, pow_mul]

theorem portion_ne (hp : 0 < p) (h : ℕ) : (portion p h).eval 1 ≠ 0 := by
  simp [portion,eval_finsetSum,hp.ne']
  omega

def tailFactor (p n : ℕ) : ℤ[X] :=
  ∏ j : Fin n, ∏ h ∈ range (j.val/p), portion p h

theorem divisor_split (p n : ℕ) :
    divisor p n (X:ℤ[X]) = (X-1)^cost p n * tailFactor p n := by
  unfold divisor tailFactor cost delta
  rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have he : (X-1 : ℤ[X])^(j.val/p) =
      ∏ _ ∈ range (j.val/p), (X-1 : ℤ[X]) := by simp
  rw [he,←prod_mul_distrib]
  simp only [portion_mul]

theorem tail_ne (hp : 0 < p) (n : ℕ) : ¬ (X-1 : ℤ[X]) ∣ tailFactor p n := by
  rw [← C_1,dvd_iff_isRoot,IsRoot.def]
  unfold tailFactor
  simp only [eval_prod]
  exact prod_ne_zero_iff.mpr fun j _ => prod_ne_zero_iff.mpr fun h _ => portion_ne hp h

theorem reduce_power (hp : 0 < p) {Q : ℤ[X]}
    (h : (X-1)^(cost p n + t) ∣ divisor p n X * Q) : (X-1)^t ∣ Q := by
  have prime : Prime (X-1 : ℤ[X]) := by simpa using (prime_X_sub_C (1:ℤ))
  rw [divisor_split,pow_add,mul_assoc,mul_dvd_mul_iff_left
    (pow_ne_zero _ prime.ne_zero)] at h
  exact prime.pow_dvd_of_dvd_mul_left _ (tail_ne hp n) h

variable (B : ℕ → ℕ → Prop) [DecidableRel B]

theorem raw_poly (p n : ℕ) :
    generating (tile B p n) = (raw B p n (X:ℤ[X])).det := by
  rw [Matrix.det_apply',generating,matchings,sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases he : IsPerfectMatching (tile B p n) π
  · rw [ite_eq_left he]
    simp only [zsmul_eq_mul,raw,of_apply,ite_eq_left (he _),weight,
      Finset.prod_pow_eq_pow_sum]
  · rw [ite_eq_right he]
    unfold IsPerfectMatching at he
    push Not at he
    obtain ⟨i,hi⟩ := he
    rw [prod_eq_zero (i:=i) (mem_univ _) (by simp [raw,hi]),mul_zero]

def reduced (p n : ℕ) : ℤ[X] := (core B p n (X:ℤ[X])).det

theorem reduced_vanish (hp : 0 < p)
    (hz : ∀ r ≤ n.choose 2, g (tile B p n) r = 0)
    (eq : n.choose 2 = cost p n + t) :
    (X-1)^(t+1) ∣ reduced B p n := by
  have h := vanish (tile B p n) hz
  rw [eq,add_assoc,raw_poly,raw_det B hp] at h
  exact reduce_power hp h

theorem reduced_eval (hp : 0 < p) (a : ℕ) (hk : k ≤ p) {z : ℂ} (hz : z^p = 1) :
    (reduced B p (p*a+k)).eval₂ (Int.castRingHom ℂ) z =
      (p:ℂ)^cost p (p*a+k) * (block B p z).det^a * (block B k z).det := by
  let f := eval₂RingHom (Int.castRingHom ℂ) z
  change f (core B p (p*a+k) (X:ℤ[X])).det = _
  have e : f X = z := by simp [f]
  rw [core_map,e,evaluate B hp a hk hz]

end BipartiteRank.Period
