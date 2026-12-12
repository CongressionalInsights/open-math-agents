import CrossSubsample
import NearbyMarks

/-!
# Recovering the opposite mark from other lines through the pivot
-/

namespace OrchardRoots.Window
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

def Listed (D : Tests (Fin r)) (Y : Finset ℝ²) (p : ℝ²) : Prop :=
  ∃ a, From Y a ∧ contains D a (chart p)

lemma Listed.mono {Z : Finset ℝ²} {p : ℝ²} (q : Listed D B p) (a : B ⊆ Z) : Listed D Z p := by
  obtain ⟨b,u,w⟩ := q
  refine ⟨b,?_,w⟩
  intro i
  obtain ⟨p,h,e⟩ := u i
  exact ⟨p,a h,e⟩

def Reads (T A : Finset Line) (v : Line → ℝ) (y x z : Line → ℝ²)
    (D : Tests (Fin r)) (m b : ℕ) (l : Line) : Prop :=
  ∀ W : Finset ℝ², b*(W.card+1) ≤ m →
    Listed D (((A ∩ near T v m y l).image x) \ W) (z l)

def unitCost (K : ℕ) := 2*K*(4*rate K)

lemma Rectangle.one_reading (p : Trio S T y x z) (o : Ordered S T h v)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (g : Partition S T v m y)
    (a : Rectangle S x z V K m B U) (mp : 0 < m) (kp : 0 < K)
    (ta : A ⊆ T) (va : V ⊆ A) (ua : U ⊆ A)
    (eq : ∀ l ∈ V, ∀ j ∈ V, g.key l = g.key j)
    {D : Tests (Fin (length (rate K)))} (d : Works (rate K) s D)
    (en : 2*K*s ≤ m) :
    ∃ l ∈ A, Reads T A v y x z D m (unitCost K) l := by
  obtain ⟨G,gu,H,hb,sup,busy,ne,lo⟩ := a.prune mp
  let Y := V.image x ∩ H
  have yes (i) (e : i ∈ G) : touches Y i :=
    ⟨x i,(a.xy p (ua.trans ta) gu sup e).1,(p.first _ (ta (ua (gu e)))).2⟩
  obtain ⟨j,ej⟩ := ne
  have hx := (a.xy p (ua.trans ta) gu sup ej).2
  obtain ⟨l,lv,t⟩ := mem_image.mp (mem_inter.mp hx).1
  have goal : z l ∈ H := t.symm ▸ (mem_inter.mp hx).2
  have k : 0 < 2*K := by positivity
  have sh := Nat.le_of_mul_le_mul_left (en.trans lo) k
  refine ⟨l,va lv,?_⟩
  intro W w
  let Z := insert (x l) W
  have size : 4*rate K*Z.card ≤ H.card := by
    apply Nat.le_of_mul_le_mul_left _ k
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_left _ (card_insert_le ..)).trans (w.trans lo)
  obtain ⟨P,q,_,_,_,b,f,hit,_⟩ := d sh (cap.subset (hb.trans a.inside))
    (fun _ e => (sup _ e).1) busy inter_subset_right yes size goal
  refine Listed.mono (show Listed D (Y ∩ P) (z l) from ⟨b,f,hit⟩) ?_
  intro u hu
  obtain ⟨mbr,own⟩ := mem_inter.mp hu
  have away : u ∉ Z := (mem_sdiff.mp (q own)).2
  obtain ⟨i,iv,rfl⟩ := mem_image.mp (mem_inter.mp mbr).1
  have diff : i ≠ l := by
    rintro rfl
    exact away (mem_insert_self ..)
  have near := class_near p o g (ta (va lv)) (ta (va iv)) (eq l lv i iv) diff
  exact mem_sdiff.mpr ⟨mem_image.mpr ⟨i,mem_inter.mpr ⟨va iv,near⟩,rfl⟩,
    fun e => away (mem_insert_of_mem e)⟩

end
end OrchardRoots.Window

#print axioms OrchardRoots.Window.Rectangle.one_reading
