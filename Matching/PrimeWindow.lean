module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# A prime window for a signed count

Any positive integer at most N! misses some prime in [N, choose N 2).
For N ≥ 30 we compare against the least common multiple of the
positive integers up to (choose N 2) - 1.
-/

@[expose] public section
namespace BipartiteRank.Digits
open Finset

theorem lcm_cover {n h d : ℕ} (hn : 0 < n) (hh : 0 < h) (hd : d < n^2)
    (hall : ∀ p, Nat.Prime p → n ≤ p → p ≤ d → p ∣ h) :
    Nat.lcmUpto d ∣ (Nat.lcmUpto n)^3 * h := by
  rw [← Nat.factorization_le_iff_dvd (Nat.lcmUpto_ne_zero d)
    (mul_ne_zero (pow_ne_zero _ (Nat.lcmUpto_ne_zero n)) hh.ne')]
  intro p
  by_cases hp : Nat.Prime p
  · rw [Nat.factorization_lcmUpto _ hp, Nat.factorization_mul
      (pow_ne_zero _ (Nat.lcmUpto_ne_zero n)) hh.ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_lcmUpto _ hp, smul_eq_mul]
    by_cases hpn : p ≤ n
    · have h0 := Nat.log_pos hp.one_lt hpn
      have h1 := Nat.lt_pow_succ_log_self hp.one_lt n
      have h2 : d < p^((p.log n + 1)*2) := by
        rw [pow_mul]
        exact hd.trans (by gcongr)
      have h3 := Nat.log_lt_of_lt_pow' (by omega) h2
      omega
    · by_cases hpd : p ≤ d
      · have h1 := hp.factorization_pos_of_dvd hh.ne' (hall p hp (by omega) hpd)
        have h2 : d < p^2 := hd.trans_le (by gcongr; omega)
        have h3 := Nat.log_lt_of_lt_pow' (by decide) h2
        omega
      · rw [Nat.log_of_lt (by omega)]
        exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

set_option exponentiation.threshold 512 in
theorem factorial_gap {n : ℕ} (hn : 30 ≤ n) :
    (Nat.factorial n)^4 < 2^(n.choose 2 - 1) := by
  have step (k : ℕ) (hk : 30 ≤ k) : (k+1)^4 < (2:ℕ)^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have he : (k+2)^4 ≤ 2 * (k+1)^4 := by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
        ring_nf
        omega
      rw [pow_succ 2 k, mul_comm _ 2]
      exact he.trans_lt (Nat.mul_lt_mul_of_pos_left ih (by decide))
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h := Nat.choose_le_choose 2 hn
    have hpos : 1 ≤ n.choose 2 := (show 1 ≤ Nat.choose 30 2 by decide).trans h
    have eq : (n+1).choose 2 - 1 = n + (n.choose 2 - 1) := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, show 1+1=2 from rfl]
      omega
    rw [Nat.factorial_succ, mul_pow, eq, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (step n hn) ih

private theorem finite_window {n h l r : ℕ} (S : Finset ℕ)
    (ha : l ≤ n) (hb : n ≤ r) (hc : 0 < h) (he : h ≤ Nat.factorial n)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ r ≤ p ∧ p < l.choose 2)
    (hw : Nat.factorial r < ∏ p ∈ S, p) :
    ∃ p : ℕ, Nat.Prime p ∧ n ≤ p ∧ p < n.choose 2 ∧ ¬p ∣ h := by
  by_contra! H
  have hd : (∏ p ∈ S, p) ∣ h := by
    refine prod_primes_dvd _ (fun p hp ↦ (hs p hp).1.prime) ?_
    intro p hp
    obtain ⟨hp', h1, h2⟩ := hs p hp
    exact H p hp' (hb.trans h1) (h2.trans_le (Nat.choose_le_choose 2 ha))
  exact hw.not_ge ((Nat.le_of_dvd hc hd).trans (he.trans (Nat.factorial_le hb)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem window {n h : ℕ} (hn : 6 ≤ n) (hh : 0 < h) (he : h ≤ Nat.factorial n) :
    ∃ p : ℕ, Nat.Prime p ∧ n ≤ p ∧ p < n.choose 2 ∧ ¬p ∣ h := by
  by_cases h6 : n ≤ 6
  · exact finite_window (l := 6) {13, 11, 7} (by omega) h6 hh he
      (by decide +kernel) (by decide +kernel)
  by_cases h8 : n ≤ 8
  · exact finite_window (l := 7) {19, 17, 13, 11} (by omega) h8 hh he
      (by decide +kernel) (by decide +kernel)
  by_cases h11 : n ≤ 11
  · exact finite_window (l := 9) {31, 29, 23, 19, 17, 13} (by omega) h11 hh he
      (by decide +kernel) (by decide +kernel)
  by_cases h19 : n ≤ 19
  · exact finite_window (l := 12) {61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19} (by omega) h19 hh he
      (by decide +kernel) (by decide +kernel)
  by_cases h29 : n ≤ 29
  · exact finite_window (l := 20) {181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107} (by omega) h29 hh he
      (by decide +kernel) (by decide +kernel)
  have h30 : 30 ≤ n := by omega
  by_contra! H
  have hbound : n.choose 2 - 1 < n^2 := by
    rw [Nat.choose_two_right]
    have : n*(n-1) < n^2 := by rw [sq]; gcongr; omega
    omega
  have h7 : 7 ≤ n.choose 2 - 1 := by
    have h := (show 8 ≤ Nat.choose 30 2 by decide).trans (Nat.choose_le_choose _ h30)
    omega
  have hd := lcm_cover (n := n) (by omega) hh hbound
    (fun p hp hp1 hp2 ↦ H p hp hp1 (by omega))
  have hL := Nat.le_of_dvd (Nat.factorial_pos n) (Nat.lcmUpto_dvd_factorial n)
  have ht := Nat.le_of_dvd (mul_pos (pow_pos (Nat.lcmUpto_pos n) 3) hh) hd
  apply (factorial_gap h30).not_ge
  calc
    _ ≤ _ := Chebyshev.two_pow_le_lcmUpto h7
    _ ≤ _ := ht
    _ ≤ (Nat.factorial n)^3 * Nat.factorial n := by gcongr
    _ = _ := (pow_succ _ 3).symm

end BipartiteRank.Digits
