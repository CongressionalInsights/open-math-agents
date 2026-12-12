import Oblique
import SparseDrawn

/-!
# The four triples of the near face and their tangent exceptions
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section


namespace Diagram

def switchI (a : Diagram) : Diagram :=
  ⟨a.p,a.d,a.w,a.q,a.h,a.b,a.r,a.z,a.x,a.v,a.u,a.t⟩

def switchK (a : Diagram) : Diagram :=
  ⟨a.z,a.b,a.r,a.h,a.q,a.d,a.w,a.p,a.t,a.u,a.v,a.x⟩

lemma injI : Function.Injective switchI :=
  (show Function.Involutive switchI from fun _ => rfl).injective

lemma injK : Function.Injective switchK :=
  (show Function.Involutive switchK from fun _ => rfl).injective

end Diagram

variable {A : Finset P} {k : ℕ} {L : Latin} {a c : Diagram} {S : Finset Diagram}

lemma Fits.switchI (g : Fits L a) : Fits L a.switchI :=
  ⟨g.near₁,g.near₀,g.near₃,g.near₂,g.far₁,g.far₀,g.far₃,g.far₂⟩

lemma Fits.switchK (g : Fits L a) : Fits L a.switchK :=
  ⟨g.near₂,g.near₃,g.near₀,g.near₁,g.far₂,g.far₃,g.far₀,g.far₁⟩

lemma Fits.reconstruct (g : Fits L a) (j : Fits L c)
    (e : a.base = c.base) (k : a.anchor = c.anchor) : a = c :=
  g.recover j (congrArg Prod.fst e) (congrArg (fun t => t.2.1) e)
    (congrArg Prod.fst k) (congrArg (fun t => t.2.1) k) (congrArg (fun t => t.2.2) k)

lemma base_count (inA : Belongs A L) (f : Diagram → Diagram) (inj : Function.Injective f)
    (g : ∀ a ∈ S, Fits L (f a)) :
    S.card ≤ (S.image fun a => (f a).base).card * A.card^3 := by
  let T := S.image fun a => (f a).base
  have bound : S.card ≤ (T ×ˢ (A ×ˢ (A ×ˢ A))).card := by
    apply card_le_card_of_injOn (fun a => ((f a).base,(f a).anchor))
    · intro a ha
      have m := g a ha
      exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_product.mpr ⟨(inA m.near₂).1,
        mem_product.mpr ⟨(inA m.far₂).1,(inA m.near₃).2.1⟩⟩⟩
    intro a ha c hc eq
    exact inj ((g _ ha).reconstruct (g _ hc) (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  rw [card_product,card_product,card_product,← mul_assoc A.card,← sq,← pow_succ] at bound
  exact bound

lemma count_flat (F G H : Curve) (cap : Capped A k) (inA : Belongs A L) (col : straight L)
    (f : Diagram → Diagram) (inj : Function.Injective f) (g : ∀ a ∈ S, Fits L (f a))
    (reg : ∀ a ∈ S, Regular F (f a).p ∧ Regular G (f a).q ∧ Regular H (f a).r)
    (e : ∀ a ∈ S, ¬proper F G H (f a).base) : S.card ≤ 6*k*A.card^4 := by
  have sm : (S.image fun a => (f a).base).card ≤ 6*k*A.card := by
    refine bad_triples (F := F) (G := G) (H := H) cap inA col ?_ ?_ ?_
    · exact image_subset_iff.mpr fun a ha => (g a ha).near₀
    · intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      exact reg a ha
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact e a ha
  exact (base_count inA f inj g).trans ((Nat.mul_le_mul_right _ sm).trans_eq (by ring))

def PreparedFace (F : Curves) (a : Diagram) := ∀ i, Regular (F i) (a.point i)

lemma PreparedFace.signs {F : Curves} (g : PreparedFace F a) : Signed F a :=
  fun i => ⟨(g i).1,rfl⟩

theorem count_flat_face {F : Curves} (cap : Capped A k) (inA : Belongs A L)
    (col : straight L) (g : ∀ a ∈ S, Fits L a) (reg : ∀ a ∈ S, PreparedFace F a)
    (fail : ∀ a ∈ S, ¬Drawn F a) : S.card ≤ 24*k*A.card^4 := by
  let m := 6*k*A.card^4
  rw [show 24*k*A.card^4 = m+(m+(m+m)) by unfold m;ring]
  apply two_cases (fun a => ¬proper (F 0) (F 1) (F 2) a.base)
  · intro T ts h
    exact count_flat (F 0) (F 1) (F 2) cap inA col id Function.injective_id
      (fun _ e => g _ (ts e)) (fun _ e =>
        ⟨reg _ (ts e) 0,reg _ (ts e) 1,reg _ (ts e) 2⟩) h
  intro T ts h0
  apply two_cases (fun a => ¬proper (F 0) (F 3) (F 6) a.switchI.base)
  · intro U ut h
    have us := ut.trans ts
    exact count_flat (F 0) (F 3) (F 6) cap inA col _ Diagram.injI
      (fun _ e => (g _ (us e)).switchI) (fun _ e =>
        ⟨reg _ (us e) 0,reg _ (us e) 3,reg _ (us e) 6⟩) h
  intro U ut h1
  apply two_cases (fun a => ¬proper (F 7) (F 4) (F 2) a.switchK.base)
  · intro V vu h
    have vs := vu.trans (ut.trans ts)
    exact count_flat (F 7) (F 4) (F 2) cap inA col _ Diagram.injK
      (fun _ e => (g _ (vs e)).switchK) (fun _ e =>
        ⟨reg _ (vs e) 7,reg _ (vs e) 4,reg _ (vs e) 2⟩) h
  intro V vu h2
  have vs := vu.trans (ut.trans ts)
  refine count_flat (F 7) (F 5) (F 6) cap inA col _ (Diagram.injI.comp Diagram.injK)
    (fun _ e => (g _ (vs e)).switchK.switchI) (fun _ e =>
      ⟨reg _ (vs e) 7,reg _ (vs e) 5,reg _ (vs e) 6⟩) ?_
  intro a ha h3
  apply fail _ (vs ha)
  exact ⟨not_not.mp (h0 _ (ut (vu ha))),not_not.mp (h1 _ (vu ha)),
    Join.flip (not_not.mp (h2 _ ha)),Join.flip h3⟩

theorem sparse_regular (D k C : ℕ) : ∃ K N : ℕ, 0 < K ∧ ∀ {L : Latin} {A : Finset P}
    {F : Curves} {S : Finset Diagram}, N ≤ A.card → Belongs A L → Capped A k → straight L →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, PreparedFace F a) → avoids A A.card K 3 → C*S.card < A.card^5 := by
  obtain ⟨K,N,kp,few⟩ := sparse_drawn D k (2*C)
  refine ⟨K,max N (2*C*(24*k)),kp,?_⟩
  intro L A F S hn inA cap col size g ok av
  let T := S.filter fun a => Drawn F a
  let U := S.filter fun a => ¬Drawn F a
  have ts : T ⊆ S := filter_subset ..
  have us : U ⊆ S := filter_subset ..
  have t : 2*C*T.card < A.card^5 := few ((le_max_left ..).trans hn) inA le_rfl cap
    size (fun _ h => g _ (ts h)) (fun _ h => (ok _ (ts h)).signs)
    (fun _ h => (mem_filter.mp h).2) av
  have u : 2*C*U.card ≤ A.card^5 := calc
    _ ≤ 2*C*(24*k*A.card^4) := Nat.mul_le_mul_left _ (count_flat_face cap inA col
      (fun _ h => g _ (us h)) (fun _ h => ok _ (us h)) (fun _ h => (mem_filter.mp h).2))
    _ = 2*C*(24*k)*A.card^4 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ ((le_max_right ..).trans hn)).trans_eq (by ring)
  rw [← show T.card+U.card = S.card from card_filter_add_card_filter_not (Drawn F)]
  nlinarith only [t,u]

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.count_flat_face
#print axioms OrchardRoots.Web.sparse_regular
