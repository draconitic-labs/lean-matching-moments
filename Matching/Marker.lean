module

public import Matching.EdgePair
import Mathlib.Tactic

/-!
# Signed sets of matchings visible in a high digit
-/

@[expose] public section
noncomputable section
open Finset MvPolynomial

namespace BipartiteRank.Digits

variable {N p d b a k : ℕ}

abbrev FieldPoly (p : ℕ) := MvPolynomial (Fin 2) (ZMod p)

def reduce (p : ℕ) (π : Perm N) : FieldPoly p :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) (f π)

theorem reduce_injective [Fact p.Prime] :
    Function.Injective (reduce (N := N) p) := by
  intro π ρ h
  apply Equiv.ext
  intro i
  have eq := congrArg (fun F : FieldPoly p => F.coeff (cell i (ρ i))) h
  simp only [reduce, coeff_map, cell_coeff, Int.coe_castRingHom] at eq
  by_contra e
  simp [e] at eq

/-- Two disjoint small multisets of permutation polynomials cannot have
all the same power sums modulo a prime bigger than both cardinalities. -/
theorem separate [Fact p.Prime] {P Q : Finset (Perm N)}
    (hne : 0 < P.card + Q.card) (hdis : Disjoint P Q)
    (hc : P.card + Q.card ≤ 2*k+1) (hs : P.card < p) (ht : Q.card < p) (hk : k < p)
    (he : ∀ b ≤ k, ∑ π ∈ P, reduce p π ^ b = ∑ π ∈ Q, reduce p π ^ b) : False := by
  have same : P.card = Q.card := by
    have h := congrArg (eval (fun _ => (0 : ZMod p))) (he 0 (by omega))
    have eq : (P.card : ZMod p) = Q.card := by simpa using h
    simpa [ZMod.val_natCast_of_lt hs, ZMod.val_natCast_of_lt ht] using congrArg ZMod.val eq
  obtain ⟨π,hπ⟩ := card_pos.mp (show 0 < P.card by omega)
  have hchar (t : ℕ) (hn : t ≠ 0) (hl : t ≤ k) : (t : FieldPoly p) ≠ 0 := by
    intro h
    have q : (t : ZMod p) = 0 := by
      simpa using congrArg (eval (fun _ => (0 : ZMod p))) h
    exact (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((ZMod.natCast_eq_zero_iff _ _).mp q))) (hl.trans_lt hk)
  have powers (b : ℕ) (hb : b ≤ k) :
      (∑ π : P, reduce p π.val ^ b) = ∑ π : Q, reduce p π.val ^ b := by
    rw [P.sum_coe_sort (fun π => reduce p π ^ b), Q.sum_coe_sort (fun π => reduce p π ^ b)]
    exact he b hb
  have h := translated_products_of_cast (fun i : P => reduce p i.val)
    (fun j : Q => reduce p j.val) (-reduce p π) hchar powers (by simp; omega) (by simp [same])
  have hz : (∏ i : P, (reduce p i.val + -reduce p π)) = 0 :=
    prod_eq_zero (mem_univ (⟨π,hπ⟩ : P)) (add_neg_cancel _)
  rw [hz] at h
  obtain ⟨j,_,hj⟩ := prod_eq_zero_iff.mp h.symm
  have hu : j.val = π := reduce_injective (p := p) (sub_eq_zero.mp (by rwa [sub_eq_add_neg]))
  exact disjoint_left.mp hdis hπ (hu ▸ j.property)

variable (E : Fin N → Fin N → Prop) [DecidableRel E]

/-- Read coefficient u from the ath power, with the matching sign. -/
def mark (a : ℕ) (u : Index) (π : Perm N) : ℤ :=
  (Equiv.Perm.sign π : ℤ) * ((f π)^a).coeff u

theorem mark_moment (u : Index) (hp : p.Prime) (hb : b*(N-1) < p)
    (hg : g E (a*p+b) = 0) :
    (∑ π ∈ matchings E, mark a u π • reduce p π ^ b) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  ext v
  rw [coeff_sum]
  by_cases hv : ∀ i, v i < p
  · have h := split_moment (a := a) E u v hp hb hv
    rw [hg, show (0 : Poly).coeff (p • u + v) = 0 from rfl, Int.cast_zero] at h
    rw [show (0 : FieldPoly p).coeff v = 0 from rfl, h]
    unfold correlation
    rw [Int.cast_sum]
    refine sum_congr rfl fun π _ => ?_
    unfold reduce mark
    rw [coeff_smul, ← map_pow, coeff_map]
    simp [zsmul_eq_mul, mul_assoc]
  · push Not at hv
    obtain ⟨i,hi⟩ := hv
    rw [show (0 : FieldPoly p).coeff v = 0 from rfl]
    refine sum_eq_zero fun π _ => ?_
    have hn : v ∉ ((f π)^b).support :=
      fun hx => hi.not_gt ((monomial_le_degreeOf i hx).trans_lt ((degree π b i).trans_lt hb))
    unfold reduce
    rw [coeff_smul, ← map_pow, coeff_map, notMem_support_iff.mp hn]
    simp

/-- At most 2k+1 nonzero marks, all equal up to sign, force a nonzero
moment between ap and ap+k. Each sign class must be smaller than p. -/
theorem rank_mark (u : Index) {c : ℤ} (hp : p.Prime) (hnz : (c : ZMod p) ≠ 0)
    (hb : k*(N-1) < p)
    (hk : k < p) (hd : a*p+k ≤ d)
    (hu : ∀ π ∈ matchings E, mark a u π = 0 ∨ mark a u π = c ∨ mark a u π = -c)
    (hc : let S := (matchings E).filter fun π => mark a u π ≠ 0
          0 < S.card ∧ S.card ≤ 2*k+1 ∧ S.card < p) :
    rank E ≤ (d : ℕ∞) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let S := (matchings E).filter fun π => mark a u π ≠ 0
  let P := S.filter fun π => mark a u π = c
  let Q := S.filter fun π => ¬ mark a u π = c
  have hh : P.card + Q.card = S.card := card_filter_add_card_filter_not _
  obtain ⟨h1,h2,h3⟩ : 0 < S.card ∧ S.card ≤ 2*k+1 ∧ S.card < p := hc
  have dis : Disjoint P Q :=
    disjoint_left.mpr fun _ hv hw => (mem_filter.mp hw).2 (mem_filter.mp hv).2
  apply rank_le_of_contradiction
  intro hg
  apply separate (p := p) (k := k) (P := P) (Q := Q) (by omega) dis (by omega) (by omega) (by omega) hk
  intro b h
  let w (π : Perm N) := mark a u π • reduce p π ^ b
  have hsum : ∑ π ∈ S, w π = 0 := by
    unfold S
    rw [sum_filter]
    refine Eq.trans (sum_congr rfl ?_) (mark_moment (a := a) (b := b) E u hp
      ((Nat.mul_le_mul_right _ h).trans_lt hb) (hg _ (by omega)))
    intro π _
    by_cases hπ : mark a u π = 0 <;> simp [w,hπ]
  have hz : (∑ π ∈ P, w π) + (∑ π ∈ Q, w π) = 0 :=
    (sum_filter_add_sum_filter_not _ (fun π => mark a u π = c) w).trans hsum
  have hpos : (∑ π ∈ P, w π) = (c : FieldPoly p) * ∑ π ∈ P, reduce p π ^ b := by
    rw [mul_sum]
    exact sum_congr rfl fun π hπ => by simp [w,(mem_filter.mp hπ).2,zsmul_eq_mul]
  have hneg : (∑ π ∈ Q, w π) = -((c : FieldPoly p) * ∑ π ∈ Q, reduce p π ^ b) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun π hπ => ?_
    obtain ⟨hS,hP⟩ := mem_filter.mp hπ
    obtain ⟨hM,hN⟩ := mem_filter.mp hS
    have hn := ((hu π hM).resolve_left hN).resolve_left hP
    simp [w,hn,zsmul_eq_mul]
  have hn : (c : FieldPoly p) ≠ 0 := fun he => hnz (by
    simpa using congrArg (eval (fun _ => (0 : ZMod p))) he)
  apply mul_left_cancel₀ hn
  rwa [hpos,hneg, ← sub_eq_add_neg, sub_eq_zero] at hz

end BipartiteRank.Digits
