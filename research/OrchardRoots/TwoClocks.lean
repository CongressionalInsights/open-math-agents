import Track
import MonotonePairs

/-!
# Only the sum of the two indices costs in the count of occupied bins
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open Sweep

variable {P : Type} {A : Finset P} {f : ℕ → P → ℝ} {z : P → ℕ → ℕ} {m n k i j : ℕ}

abbrev Key (P : Type) := (P × ℕ) × ℕ × ℕ

def stamp (A : Finset P) (f : ℕ → P → ℝ) (z : P → ℕ → ℕ) (m : ℕ) (p : P) (i : ℕ) :
    Key P := ((p,(box A f m i p).1),(box A f m i p).2,period A f z m p i)

def stamps (A : Finset P) (f : ℕ → P → ℝ) (z : P → ℕ → ℕ) (m n : ℕ) :=
  A.biUnion fun p => (range (n+1)).image (stamp A f z m p)

lemma in_stamps {p : P} (hp : p ∈ A) (le : i ≤ n) :
    stamp A f z m p i ∈ stamps A f z m n :=
  mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_iff.mpr le),rfl⟩⟩

lemma unstamp {p : P} {b t s : ℕ} (h : ((p,b),t,s) ∈ stamps A f z m n) :
    p ∈ A ∧ ∃ i ≤ n, box A f m i p = (b,t) ∧ period A f z m p i = s := by
  obtain ⟨q,hq,e⟩ := mem_biUnion.mp h
  obtain ⟨i,hi,eq⟩ := mem_image.mp e
  rcases Prod.mk.inj eq with ⟨a,c⟩
  rcases Prod.mk.inj a with ⟨rfl,d⟩
  rcases Prod.mk.inj c with ⟨f',g⟩
  exact ⟨hq,i,Nat.lt_succ_iff.mp (mem_range.mp hi),Prod.ext d f',g⟩

def arrivals (A : Finset P) (f : ℕ → P → ℝ) (m n : ℕ) : Finset ((P × ℕ) × ℕ) :=
  (boxes A f m n).biUnion fun b => (pool A f m n b).image fun p => ((p,b.1),b.2)

def bands (A : Finset P) (f : ℕ → P → ℝ) (z : P → ℕ → ℕ) (m n : ℕ) (p : P) (s : ℕ) :=
  ((range (n+1)).filter fun i => period A f z m p i = s).image
    fun i => rank A f i p / m

def locations (A : Finset P) (f : ℕ → P → ℝ) (z : P → ℕ → ℕ) (m n : ℕ) :
    Finset ((P × ℕ) × ℕ) :=
  A.biUnion fun p => (range (2*A.card/m+1)).biUnion fun s =>
    (bands A f z m n p s).image fun b => ((p,b),s)

theorem two_clocks (ok : Meter A z) (s : Once f) (m n : ℕ) :
    (stamps A f z m n).card ≤ (arrivals A f m n).card + (locations A f z m n).card := by
  apply chain_count
  · rintro ⟨p,b⟩ t d h
    obtain ⟨hp,i,le,e,_⟩ := unstamp h
    exact mem_biUnion.mpr ⟨(b,t),e ▸ used le,
      mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,i,le,e⟩,rfl⟩⟩
  · rintro ⟨p,b⟩ t d h
    obtain ⟨hp,i,le,e,rfl⟩ := unstamp h
    refine mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr
      ⟨_,mem_range.mpr (Nat.lt_succ_iff.mpr (period_le ok hp s)),mem_image.mpr ⟨b,?_,rfl⟩⟩⟩
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr le),rfl⟩,
      congrArg Prod.fst e⟩
  rintro ⟨p,b⟩ t d u v h g lt
  obtain ⟨hp,i,_,a,rfl⟩ := unstamp h
  obtain ⟨_,j,_,c,rfl⟩ := unstamp g
  have tag_eq (x w : ℕ) (e : box A f m x p = (b,w)) : tag A f m b x = w := by
    have t := congrArg Prod.snd e
    change tag A f m (rank A f x p / m) x = w at t
    have q : rank A f x p / m = b := congrArg Prod.fst e
    rwa [q] at t
  apply period_mono ok hp
  by_contra! d
  have e : tag A f m b j ≤ tag A f m b i := Nat.div_le_div_right ((clock_mono A f m b) d.le)
  rw [tag_eq _ _ c,tag_eq _ _ a] at e
  exact lt.not_ge e

end
end OrchardRoots.History

#print axioms OrchardRoots.History.two_clocks
