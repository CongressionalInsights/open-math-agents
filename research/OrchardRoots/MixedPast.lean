import LastRanks

/-!
# Reading at least one of two marks from a separated earlier interval
-/

namespace OrchardRoots.Gap
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

open Recover (Works length)
open Freeze (From contains degree touches)
open Shift (Tests)
open History (Ordered)
variable {r s b : ℕ} {D : Tests (Fin r)}

open Window (Listed Uniform Reads Rectangle near rate)
open History (position position_mono position_inj position_lt)
variable {g d i f : ℕ} {F : Tests (Fin i)} {H Y Z : Finset ℝ²} {q : ℝ²}

variable {P : Partition S T v m y}
open Window (single_class class_near)

open Window (unitCost)

def inferred (F : Tests (Fin i)) (T A : Finset Line) (v : Line → ℝ)
    (y x z : Line → ℝ²) (m g : ℕ) (l : Line) (q : ℝ²) :=
  ∀ W : Finset ℝ², W.card ≤ g → q ∈ step F (both T A v y x z m (4*g) l \ W)

def EitherMark (F : Tests (Fin i)) (T A : Finset Line) (v : Line → ℝ)
    (y x z : Line → ℝ²) (m g : ℕ) (l : Line) :=
  inferred F T A v y x z m g l (x l) ∨ inferred F T A v y x z m g l (z l)

lemma one_of_two (p : Trio S T y x z) (o : Ordered S T h v)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (P : Partition S T v m y)
    (a : Rectangle S x z V K m B U) (mp : 0 < m) (kp : 0 < K) (gp : 0 < g)
    (ta : A ⊆ T) (va : V ⊆ A) (ua : U ⊆ A)
    (eq : ∀ l ∈ V, ∀ j ∈ V, P.key l = P.key j)
    {F : Tests (Fin (length (rate K)))} (d : Works (rate K) s F)
    (en : 2*K*s ≤ m) (room : unitCost K*(9*g) ≤ m) :
    ∃ l ∈ A, EitherMark F T A v y x z m g l := by
  obtain ⟨G,gu,H,hb,sup,busy,ne,lo⟩ := a.prune mp
  let Y := (V.image x ∪ V.image z) ∩ H
  have yes (i) (e : i ∈ G) : touches Y i := by
    obtain ⟨j,k⟩ := mem_inter.mp (a.xy p (ua.trans ta) gu sup e).1
    exact ⟨x i,mem_inter.mpr ⟨mem_union.mpr (Or.inl j),k⟩,
      (p.first _ (ta (ua (gu e)))).2⟩
  have live : (active V x z H).Nonempty := by
    obtain ⟨e,w⟩ := ne
    obtain ⟨j,k⟩ := mem_inter.mp (a.xy p (ua.trans ta) gu sup w).1
    obtain ⟨i,q,v⟩ := mem_image.mp j
    exact ⟨i,mem_filter.mpr ⟨q,Or.inl (v.symm ▸ k)⟩⟩
  obtain ⟨l,el,last⟩ := exists_max_image _ (index T v y) live
  obtain ⟨lv,goal⟩ := mem_filter.mp el
  have pos : 0 < 2*K := by positivity
  have sh := Nat.le_of_mul_le_mul_left (en.trans lo) pos
  have get (q) (hq : q ∈ H) : inferred F T A v y x z m g l q := by
    intro W w
    let L := dropped T V v y x z (4*g) l
    have sz : (W ∪ L).card ≤ 9*g := by
      have n : L.card ≤ 2*(4*g) := dropped_size p o P (va.trans ta) eq lv _
      exact (card_union_le ..).trans (by omega)
    have size : 4*rate K*(W ∪ L).card ≤ H.card := by
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [←mul_assoc]
      exact (Nat.mul_le_mul_left _ sz).trans (room.trans lo)
    obtain ⟨R,k,_,_,_,b,f,hit,_⟩ := d sh (cap.subset (hb.trans a.inside))
      (fun _ e => (sup _ e).1) busy inter_subset_right yes size hq
    apply mem_step.mpr
    refine Or.inr (Listed.mono (show Listed F (Y ∩ R) q from ⟨b,f,hit⟩) ?_)
    intro t ht
    obtain ⟨j,r⟩ := mem_inter.mp ht
    have away := (mem_sdiff.mp (k r)).2
    refine mem_sdiff.mpr ⟨?_,fun h => away (mem_union.mpr (Or.inl h))⟩
    exact leader p o P ta va eq el last (by positivity : 0 < 4*g)
      (mem_sdiff.mpr ⟨j,fun h => away (mem_union.mpr (Or.inr h))⟩)
  exact ⟨l,va lv,goal.imp (get _) (get _)⟩

end
end OrchardRoots.Gap

#print axioms OrchardRoots.Gap.one_of_two
