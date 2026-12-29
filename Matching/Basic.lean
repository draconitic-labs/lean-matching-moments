module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Signed matching moments

The definitions follow the bipartite matching rank challenge of Vivek Pandey.
In particular, a nonzero zeroth moment counts towards the rank.
-/

@[expose] public section

noncomputable section
open MvPolynomial Finset

namespace BipartiteRank

variable {N : ℕ}

abbrev Poly := MvPolynomial (Fin 2) ℤ
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def f (π : Perm N) : Poly :=
  ∑ i : Fin N, X 0 ^ i.val * X 1 ^ (π i).val

abbrev IsPerfectMatching (E : Fin N → Fin N → Prop) (π : Perm N) : Prop :=
  ∀ i, E i (π i)

variable (E : Fin N → Fin N → Prop) [DecidableRel E]

abbrev matchings : Finset (Perm N) := univ.filter (IsPerfectMatching E)

def g (d : ℕ) : Poly :=
  ∑ π ∈ matchings E, (Equiv.Perm.sign π : ℤ) • f π ^ d

def rank : ℕ∞ := ⨅ d ∈ {m : ℕ | g E m ≠ 0}, (d : ℕ∞)

theorem rank_le_of_ne {m d : ℕ} (hle : m ≤ d) (h : g E m ≠ 0) :
    rank E ≤ (d : ℕ∞) :=
  le_trans (b := (m : ℕ∞)) (iInf₂_le m h) (ENat.natCast_le_natCast.mpr hle)

theorem rank_eq_of_first {d : ℕ} (h : g E d ≠ 0) (hl : ∀ j < d, g E j = 0) :
    rank E = (d : ℕ∞) := by
  refine le_antisymm (rank_le_of_ne E le_rfl h) (le_iInf₂ fun j hj ↦ ?_)
  exact ENat.natCast_le_natCast.mpr (le_of_not_gt fun hj' ↦ hj (hl j hj'))

theorem rank_le_of_contradiction {d : ℕ} (h : (∀ m ≤ d, g E m = 0) → False) :
    rank E ≤ (d : ℕ∞) := by
  by_contra hn
  apply h
  exact fun m hm ↦ Classical.byContradiction fun hg ↦ hn (rank_le_of_ne E hm hg)

end BipartiteRank
