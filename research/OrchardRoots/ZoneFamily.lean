import OneBlock
import FewerWires
import UniformWindows

/-!
# A single dense group of actual four-point lines near a fixed reference
-/

namespace OrchardRoots.Broad
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Track (Busy supports star dense_restriction)
open Freeze (touches)
open Shift (Tests)
open Recover (Works length)
open Gap (step cost)

variable {S B Y Z W A : Finset ℝ²} {T U V N : Finset Line}
  {l k : Line} {p q : ℝ²} {m n i L R C H : ℕ}
variable {t r : ℕ} {D : Tests (Fin (length L))}

open History (Partition Ordered Trio Marked zone position position_inj)
open Window (inZone sample size_sample zoneRate)
open Gap (Earlier index)
variable {X G : Finset ℝ²} {A₀ V₀ : Finset Line}
   {x y z : Line → ℝ²} {h : ℝ} {v : Line → ℝ} {g K : ℕ}
   {P : Partition S T v m y} {c : Box}

open Zone (Good relative relative_value allInputs Prior budget Wires)
variable {d M : ℕ} {F : Tests (Fin r)} {a : ℝ²} {ρ s : ℝ} {E : ℝ² → Finset ℝ²}

open Grouping (Close nearby unique)
variable {j i₀ : Line} {f : ℕ}

open scoped symmDiff
variable {b e N₀ : ℕ} {I : ℝ² → Finset (Finset ℝ²)} {τ σ : ℝ}

open Band (above Near Fits)
variable {Q : Finset ℝ²} {𝓕 : Finset (Finset ℝ²)} {j₁ j₂ : Line}


def Shallow (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (a : ℝ²) (d : ℕ) := ∀ l ∈ T, ∀ p ∈ S, p ∈ l →
      Near (relative h 1 a) S d (v l) p

lemma level (tr : Trio S T y x z) (o : Ordered S T h v) (el : l ∈ T)
    (a : ℝ²) (i : p ∈ S) (j : p ∈ l) :
    (relative h 1 a).value (y l) (v l) = (relative h 1 a).value p (v l) := by
  rw [relative_value,relative_value,o _ el _ (tr.pivot _ el).1 (tr.pivot _ el).2 _ i j]

def Short (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (a : ℝ²) (y : Line → ℝ²) (m : ℕ) :=
  ∀ l ∈ T, ∀ k ∈ T, Belt.dist (above (relative h 1 a) S (v l) (y l))
    (above (relative h 1 a) S (v k) (y k)) ≤ 26*m

def charge (C : ℕ) := 462*(4100000*C)

lemma short_piece (u : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (tr : Trio S T y x z) (o : Ordered S T h v) (near : Shallow S T h v a d)
    (mp : 0 < m) (ma : m ≤ S.card) (md : m ≤ d) (large : S.card*d < C*T.card) :
    ∃ A ⊆ S, ∃ V ⊆ T, Short S V h v a y m ∧ supports S A V ∧
      ∃ B U, Piece A V m (charge C) B U := by
  let J := relative h 1 a
  have speed := Zone.relative_inj u one_ne_zero a
  have ties := Zone.relative_cap cap one_ne_zero a h
  obtain ⟨i,l,e⟩ := Band.one_block speed ties mp ma md C (x₀ := y) (v₀ := v)
    (fun b j => (tr.pivot _ j).1)
    (fun b j => near b j _ (tr.pivot _ j).1 (tr.pivot _ j).2) large
  let A := Band.belt J S i m l
  let V := Band.block J S T y v i m l
  have sub : A ⊆ S := filter_subset ..
  have vt : V ⊆ T := filter_subset ..
  have short : Short S V h v a y m := by
    intro k el j ej
    obtain ⟨_,f,b⟩ := mem_filter.mp el
    obtain ⟨_,g,d⟩ := mem_filter.mp ej
    exact Band.diameter speed ties mp f g b d
  have inA (k) (j : k ∈ V) (p) (ep : p ∈ S) (b : p ∈ k) : p ∈ A := by
    obtain ⟨z,g,l⟩ := mem_filter.mp j
    exact mem_filter.mpr ⟨ep,v k,g.same (level tr o z a ep b),l⟩
  have held : supports S A V := fun k j => ⟨mem_after_restriction sub
    (tr.sub _ (vt j)) (inA k j),inA k j⟩
  refine ⟨A,sub,V,vt,short,held,?_⟩
  have nz := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.pow_pos (n := 2) mp).trans_le e))
  obtain ⟨k,j⟩ := nz
  have ne : A.Nonempty := ⟨_,inA k j _ (tr.pivot _ (vt j)).1 (tr.pivot _ (vt j)).2⟩
  have n : A.card ≤ 21*m := Band.belt_size speed ties mp i l
  apply select_piece (fun k j => (held k j).1) ne
  exact (Nat.add_le_add (Nat.mul_le_mul_left m n) (Nat.pow_le_pow_left n 2)).trans
    ((show m*(21*m)+(21*m)^2 = 462*m^2 by ring).le.trans ((Nat.mul_le_mul_left 462 e).trans_eq
      (mul_assoc ..).symm))

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.short_piece
