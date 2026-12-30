module

public import Matching.PeriodDivisor
public import Matching.MinusAverage
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Norm estimates at prime order
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Period

open Matrix Polynomial Fourier
variable {p k a : ℕ}

theorem twice (n : ℕ) : n.choose 2 * 2 = n*(n-1) := by
  rw [Nat.choose_two_right,←sum_range_id,sum_range_id_mul_two]

def mass (p : ℕ) (f : ℂ → ℂ) := ∏ z ∈ primitiveRoots p ℂ, ‖f z‖^2

theorem mass_nonneg (p : ℕ) (f : ℂ → ℂ) : 0 ≤ mass p f :=
  prod_nonneg fun _ _ => sq_nonneg _

theorem mass_floor (hp : p.Prime) (Q : ℤ[X]) {t : ℕ}
    (hd : (X-1)^t ∣ Q) {v : ℂ} (hv : IsPrimitiveRoot v p)
    (hne : Q.eval₂ (Int.castRingHom ℂ) v ≠ 0) :
    (p:ℝ)^(t*2) ≤ mass p (fun z => Q.eval₂ (Int.castRingHom ℂ) z) := by
  obtain ⟨b,hb⟩ := product_factor hp hd
  have bne : b ≠ 0 := by
    intro eq
    rw [eq,Int.cast_zero,mul_zero] at hb
    obtain ⟨z,hz,e⟩ := prod_eq_zero_iff.mp hb
    have h := (mem_primitiveRoots hp.pos).mp hz
    cases p with
    | zero => exact hp.ne_zero rfl
    | succ n => exact hne (root_transport h hv Q e)
  have eb : 1 ≤ ‖(b:ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs bne
  unfold mass
  rw [prod_pow,←norm_prod,hb,norm_mul,norm_pow,Complex.norm_natCast,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) eb) _

variable (B : ℕ → ℕ → Prop) [DecidableRel B]

def capped (p k : ℕ) : Prop :=
  mass p (fun z => (block B k z).det) ≤ (p:ℝ)^(k.choose 2*2)

theorem cap_main (hp : p.Prime) : capped B p p := by
  unfold capped mass
  rw [twice,pow_mul]
  have hc := (Complex.card_primitiveRoots p).trans (Nat.totient_prime hp)
  rw [←hc,←prod_const]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro z hz
  have h := ((mem_primitiveRoots hp.pos).mp hz).norm'_eq_one hp.ne_zero
  change ‖(masked (corner B p) z).det‖^2 ≤ _
  apply det_bound hp.pos
  rw [squared _ _ h]
  have e : entries (corner B p) ≤ p*p := by
    unfold entries
    exact (sum_le_sum (g:=fun _ => p) (fun i _ => by
      simpa using card_le_univ (univ.filter fun j => corner B p i j))).trans (by simp)
  exact_mod_cast e

theorem cap_almost (hp : (k+1).Prime) : capped B (k+1) k := by
  unfold capped
  rw [twice,Nat.cast_add,Nat.cast_one]
  exact conjugate_bound (corner B k) hp

theorem mass_reduced (hp : p.Prime) (a : ℕ) (hk : k ≤ p) :
    mass p (fun z => (reduced B p (p*a+k)).eval₂ (Int.castRingHom ℂ) z) =
    (p:ℝ)^(cost p (p*a+k)*(p-1)*2) *
      (mass p (fun z => (block B p z).det))^a * mass p (fun z => (block B k z).det) := by
  unfold mass
  let m := cost p (p*a+k)
  let s := primitiveRoots p ℂ
  calc
    _ = ∏ z ∈ s, (((p:ℝ)^m)^2 * (‖(block B p z).det‖^2)^a * ‖(block B k z).det‖^2) := by
      apply prod_congr rfl
      intro z hz
      dsimp only
      rw [reduced_eval B hp.pos a hk ((mem_primitiveRoots hp.pos).mp hz).pow_eq_one,
        norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast,mul_pow,mul_pow,
        ←pow_mul ‖(block B p z).det‖ a,←pow_mul ‖(block B p z).det‖ 2,Nat.mul_comm a 2]
    _ = _ := by
      have hc : s.card = p-1 := (Complex.card_primitiveRoots p).trans (Nat.totient_prime hp)
      rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_pow,hc,←pow_mul,←pow_mul]
      simp only [m,Nat.mul_assoc,Nat.mul_comm 2 (p-1),s]

end BipartiteRank.Period
