import SparseFans
import OrderedPairs

/-!
# The actual later lines with six earlier simultaneous partners
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U D : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C B : ℕ}
variable {y x z : Line → ℝ²} {E : Finset (ℝ² × ℝ²)}

variable {f : Fin 7 → Line → Line}

def Held (E : Finset (ℝ² × ℝ²)) (x : Line → ℝ²) (L M : Line) :=
  (x L,x M) ∈ E

def Focus (T : Finset Line) (v : Line → ℝ) (m : ℕ) (E : Finset (ℝ² × ℝ²))
    (y x z : Line → ℝ²) (L : Line) (t : Fin 7 → Line) : Prop :=
  t 0 = L ∧ Function.Injective t ∧ ∀ i, i ≠ 0 →
    t i ∈ past T v m (y L) L ∧ y (t i) = y L ∧ Held E x L (t i) ∧ Held E z L (t i)

def foci (T : Finset Line) (v : Line → ℝ) (m : ℕ) (E : Finset (ℝ² × ℝ²))
    (y x z : Line → ℝ²) :=
  T.filter fun l => ∃ t, Focus T v m E y x z l t

lemma focus_of_block (sub : D ⊆ T) (inj : Set.InjOn v (↑D))
    (same : ∀ i ∈ D, ∀ j ∈ D, y j = y i)
    (near : ∀ i ∈ D, ∀ j ∈ D, v j < v i → j ∈ past T v m (y i) i)
    (b : Block D v 7 (fun i j => Held E x i j ∧ Held E z i j)) :
    ∃ L ∈ D, L ∈ foci T v m E y x z := by
  obtain ⟨V,s,k,h⟩ := b
  obtain ⟨t,q,lt⟩ := ascending (inj.mono s) k
  let a (i : Fin 7) := t i.rev
  have d (i : Fin 7) := s (q i.rev)
  have on : Function.Injective a := by
    intro i j e
    have st : StrictMono (v ∘ t) := lt
    exact Fin.rev_injective (st.injective (congrArg v e))
  refine ⟨a 0,d 0,mem_filter.mpr ⟨sub (d 0),a,rfl,on,?_⟩⟩
  intro i ni
  have e : v (a i) < v (a 0) := lt _ _ (Fin.rev_lt_rev.mpr (Fin.pos_iff_ne_zero.mpr ni))
  exact ⟨near _ (d 0) _ (d i) e,same _ (d 0) _ (d i),h _ (q _) _ (q _) e⟩

structure PointsTo (T D : Finset Line) (v : Line → ℝ) (m : ℕ)
    (E : Finset (ℝ² × ℝ²)) (y x z : Line → ℝ²) (f : Fin 7 → Line → Line) : Prop where
  sub : D ⊆ T
  ref : ∀ L ∈ D, Focus T v m E y x z L (fun i => f i L)

lemma PointsTo.thin (g : PointsTo T D v m E y x z f) (a : Marked S T x)
    (b : E.card ≤ B*S.card) : Thin S D (B+1) f x := by
  intro i
  by_cases eq : i = 0
  · have sub : (D.image fun L => (x (f 0 L),x (f i L))) ⊆ S.image fun p => (p,p) := by
      intro p h
      obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨x l,(a _ (g.sub hl)).1,by rw [eq,show f 0 l = l from (g.ref _ hl).1]⟩
    exact (card_le_card sub).trans (card_image_le.trans (by rw [add_mul,one_mul];omega))
  refine (card_le_card ?_).trans (b.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  intro p h
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h
  rw [show f 0 l = l from (g.ref _ hl).1]
  exact ((g.ref _ hl).2.2 i eq).2.2.1

lemma PointsTo.flip (g : PointsTo T D v m E y x z f) : PointsTo T D v m E y z x f :=
  ⟨g.sub,fun l h => ⟨(g.ref l h).1,(g.ref l h).2.1,fun i k =>
    let t := (g.ref l h).2.2 i k
    ⟨t.1,t.2.1,t.2.2.2,t.2.2.1⟩⟩⟩

end
end OrchardRoots.History

#print axioms OrchardRoots.History.focus_of_block
#print axioms OrchardRoots.History.PointsTo.thin
