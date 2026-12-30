module

public import Matching.Basic
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic

/-!
# Separating two matching moments with a prime

For a low moment b satisfying b(N-1) < p, multiplication by the
p-th power of a second moment keeps both coefficient indices visible
modulo p. The same integer correlation is detected by different primes.
-/

@[expose] public section
noncomputable section
open Finset MvPolynomial

namespace BipartiteRank.Digits
abbrev Index := Fin 2 →₀ ℕ
variable {N p a b d : ℕ}

theorem digits {s t u v : Index} (ht : ∀ i, t i < p) (hv : ∀ i, v i < p) :
    p • s + t = p • u + v ↔ s = u ∧ t = v := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have e (i : Fin 2) : p * s i + t i = p * u i + v i := by
    simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using
      congrArg (fun w : Index ↦ w i) h
  have f : t = v := by
    ext i
    have z := congrArg (· % p) (e i)
    simpa [Nat.add_mod, Nat.mod_eq_of_lt (ht i), Nat.mod_eq_of_lt (hv i)] using z
  subst v
  refine ⟨?_, rfl⟩
  ext i
  exact Nat.eq_of_mul_eq_mul_left (Nat.zero_le _ |>.trans_lt (ht i))
    (Nat.add_right_cancel (e i))

theorem block (P Q : Poly) (u v : Index)
    (hq : ∀ i, Q.degreeOf i < p) (hv : ∀ i, v i < p) :
    (expand p P * Q).coeff (p • u + v) = P.coeff u * Q.coeff v := by
  conv_lhs => rw [P.as_sum, Q.as_sum]
  simp only [map_sum, sum_mul, expand_monomial, mul_sum, monomial_mul_monomial,
    coeff_sum, coeff_monomial]
  have hq' : ∀ w ∈ Q.support, ∀ i, w i < p :=
    fun _ hw i ↦ (monomial_le_degreeOf i hw).trans_lt (hq i)
  rw [sum_comm, Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro w hw h
      simp [digits (hq' w hw) hv, h]
    · intro h
      simp [notMem_support_iff.mp h]
  · intro w hw h
    exact sum_eq_zero fun r hr ↦ by simp [digits (hq' r hr) hv, h]
  · intro h
    simp [notMem_support_iff.mp h]

theorem degree (π : Perm N) (b : ℕ) (i : Fin 2) :
    ((f π)^b).degreeOf i ≤ b*(N-1) := by
  refine (degreeOf_pow_le i (f π) b).trans (Nat.mul_le_mul_left _ ?_)
  unfold f
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  have hj := j.isLt
  have hk := (π j).isLt
  fin_cases i <;> simp [degreeOf_X_pow_of_ne] <;> omega

variable (E : Fin N → Fin N → Prop) [DecidableRel E]

def correlation (a b : ℕ) (u v : Index) : ℤ :=
  ∑ π ∈ matchings E, (Equiv.Perm.sign π : ℤ) *
    (((f π)^a).coeff u * ((f π)^b).coeff v)

theorem split_moment (u v : Index) (hp : p.Prime) (hb : b*(N-1) < p)
    (hv : ∀ i, v i < p) :
    ((g E (a*p+b)).coeff (p • u + v) : ZMod p) =
    (correlation E a b u v : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  unfold g correlation
  rw [coeff_sum, Int.cast_sum, Int.cast_sum]
  refine sum_congr rfl fun π _ ↦ ?_
  have eqn : MvPolynomial.map (Int.castRingHom (ZMod p)) (f π ^ (a*p+b)) =
      MvPolynomial.map (Int.castRingHom (ZMod p)) (expand p (f π ^ a) * (f π ^ b)) := by
    rw [pow_add, pow_mul, map_mul, map_mul, map_pow, MvPolynomial.map_expand,
      MvPolynomial.expand_zmod]
  have h := congrArg (fun q : MvPolynomial (Fin 2) (ZMod p) ↦ q.coeff (p • u + v)) eqn
  simp only [coeff_map, Int.coe_castRingHom, block _ _ _ _ (fun i ↦ (degree π b i).trans_lt hb) hv] at h
  rw [coeff_smul]
  simp only [zsmul_eq_mul, Int.cast_mul]
  rw [h]
  simp

theorem rank_of_prime (u v : Index) (hp : p.Prime) (hb : b*(N-1) < p)
    (hv : ∀ i, v i < p) (hd : a*p+b ≤ d)
    (hne : ¬ (p : ℤ) ∣ correlation E a b u v) : rank E ≤ (d : ℕ∞) := by
  apply rank_le_of_ne E hd
  intro h
  apply hne
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p, ← split_moment E u v hp hb hv, h]
  simp

end BipartiteRank.Digits
