module

public import Matching.Jet
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
# Passing from geometric variables to the order at one

Use both variables equal to 1+X. After removing a common translate,
divide by X² to recover the dot product of the two labels at X=0.
The falling factorials are the test polynomials for binomial coefficients.
-/

@[expose] public section
noncomputable section
open Polynomial Finset
namespace BipartiteRank.Fourier

variable {n d : ℕ}

def weight (π : Perm n) : ℕ := ∑ i, i.val * (π i).val

def inc (i : Fin n) : ℚ[X] := ∑ j ∈ range i.val, (1+X)^j

def normalized (π : Perm n) : ℚ[X] := ∑ i, inc i * inc (π i)

def offset (n : ℕ) : ℚ[X] := (n:ℚ[X]) - 2 * ∑ i : Fin n, (1+X)^i.val

theorem multiply_inc (i : Fin n) : X * inc i = (1+X)^i.val - 1 := by
  calc
    _ = ((1+X : ℚ[X])-1) * inc i := by ring
    _ = _ := mul_geom_sum (1+X : ℚ[X]) i.val

theorem centered (π : Perm n) :
    X^2 * normalized π = Jet.path (1+X) (1+X) π + offset n := by
  let y := fun i : Fin n => (1+X : ℚ[X])^i.val
  have h (i : Fin n) : X^2 * (inc i * inc (π i)) =
      y i * y (π i) - y i - y (π i) + 1 := by
    rw [show X^2 * (inc i * inc (π i)) = (X*inc i)*(X*inc (π i)) by ring,
      multiply_inc, multiply_inc]
    dsimp [y]
    ring
  have e : ∑ i, y (π i) = ∑ i, y i := Equiv.sum_comp π y
  unfold normalized
  rw [Finset.mul_sum]
  simp only [h, sum_add_distrib, sum_sub_distrib, e, sum_const,card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  unfold y Jet.path offset
  ring

theorem eval_normalized (π : Perm n) : (normalized π).eval 0 = (weight π : ℚ) := by
  simp [normalized, inc, weight, eval_finsetSum]

variable (E : Fin n → Fin n → Prop) [DecidableRel E]

def generating : ℤ[X] :=
  ∑ π ∈ matchings E, (Equiv.Perm.sign π : ℤ) • X^(weight π)

theorem sum_choose (hz : ∀ m ≤ d, g E m = 0) (m : ℕ) (hm : m ≤ d) :
    ∑ π ∈ matchings E, (Equiv.Perm.sign π : ℤ) *
      ((weight π).choose m : ℤ) = 0 := by
  have h := Jet.test_zero E (z:=normalized) (a:=X^2)
    (fun π _ => centered π) (by simp) hz (descPochhammer ℚ m) (by simpa)
  have he := congrArg (evalRingHom (0:ℚ)) h
  simp only [map_sum,map_zero,map_zsmul,coe_evalRingHom,eval_comp,eval_normalized,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose] at he
  have h1 : (m.factorial : ℚ) * ∑ π ∈ matchings E, (Equiv.Perm.sign π : ℤ) *
      ((weight π).choose m : ℚ) = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans (sum_congr rfl ?_) he
    intro i hi
    simp only [zsmul_eq_mul,Nat.cast_mul]
    ring
  have h2 := (mul_eq_zero.mp h1).resolve_left (by positivity)
  exact_mod_cast h2

theorem vanish (hz : ∀ m ≤ d, g E m = 0) :
    (X-1)^(d+1) ∣ generating E := by
  rw [← C_1, X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  intro m hm
  unfold generating
  rw [Polynomial.sum_comp, finsetSum_coeff]
  refine Eq.trans (sum_congr rfl ?_) (sum_choose E hz m (by omega))
  intro π _
  simp [zsmul_eq_mul, coeff_X_add_one_pow]

end BipartiteRank.Fourier
