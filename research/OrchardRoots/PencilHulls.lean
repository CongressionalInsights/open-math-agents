import PencilCover

/-!
# Testing angular covers only on the original marked lines
-/

namespace OrchardRoots.Cuts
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

open Window (Uniform near Listed few_listed Reads)
variable {M H : ℕ} {E : ℝ² → Finset ℝ²}

variable {ι : Type*} {I : Finset ι} {P : ι → ℝ²} {L R' : ι → ℝ} {f : Line → ι}

lemma mem_overlap {β : Type*} {π : ι → β} {i j : ι} :
    j ∈ overlap I π L R' i ↔ j ∈ I ∧ π j = π i ∧ L j ≤ L i ∧ L i ≤ R' j :=
  mem_filter

def spans (A : Finset Line) (v : Line → ℝ) (f : Line → ι) (j : ι) (t : ℝ) :=
  (∃ l ∈ A, f l = j ∧ v l ≤ t) ∧ ∃ l ∈ A, f l = j ∧ t ≤ v l

def meeting (A : Finset Line) (v : Line → ℝ) (P : ι → ℝ²) (f : Line → ι)
    (y : Line → ℝ²) (l : Line) :=
  (A.image f).filter fun j => P j = y l ∧ spans A v f j (v l)

/-- Each angular hull starts on a genuine line. Thus checking only
the actual directions of the marked family suffices. -/
lemma hulls (v : Line → ℝ) (site : ∀ l ∈ A, y l = P (f l))
    (fits : ∀ l ∈ A, ∀ j ∈ A, f j = f l → x j ∈ E (x l))
    (dep : ∀ l ∈ A, (meeting A v P f y l).card ≤ H) :
    ∃ L R', Cover A v x y (A.image f) P L R' f E H := by
  let J (i) := A.filter fun j => f j = i
  have one (i) (e : i ∈ A.image f) :
      ∃ u w : ℝ, (∃ l ∈ J i, v l = u) ∧ (∃ l ∈ J i, v l = w) ∧
        ∀ l ∈ J i, u ≤ v l ∧ v l ≤ w := by
    obtain ⟨l,t,eq⟩ := mem_image.mp e
    have ne : (J i).Nonempty := ⟨l,mem_filter.mpr ⟨t,eq⟩⟩
    obtain ⟨a,ha,lo⟩ := exists_min_image (J i) v ne
    obtain ⟨b,hb,hi⟩ := exists_max_image (J i) v ne
    exact ⟨v a,v b,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,fun j g => ⟨lo j g,hi j g⟩⟩
  choose! L W hL hW hw using one
  have inc (l : Line) (e : l ∈ A) : L (f l) ≤ v l ∧ v l ≤ W (f l) :=
    hw _ (mem_image_of_mem _ e) _ (mem_filter.mpr ⟨e,rfl⟩)
  refine ⟨L,W,?_,?_,fun _ e => mem_image_of_mem _ e,site,
    fun l e => (inc l e).1,fun l e => (inc l e).2,fits⟩
  · intro i hi
    obtain ⟨l,el,rfl⟩ := mem_image.mp hi
    exact (inc l el).1.trans (inc l el).2
  intro i hi
  obtain ⟨l,el,t⟩ := hL i hi
  obtain ⟨a,d⟩ := mem_filter.mp el
  refine (card_le_card ?_).trans (dep l a)
  intro j ej
  obtain ⟨b,c,g,k⟩ := mem_overlap.mp ej
  obtain ⟨m,em,u⟩ := hL j b
  obtain ⟨n,en,w⟩ := hW j b
  obtain ⟨m₁,m₂⟩ := mem_filter.mp em
  obtain ⟨n₁,n₂⟩ := mem_filter.mp en
  refine mem_filter.mpr ⟨b,by rw [site _ a,d,c],⟨m,m₁,m₂,?_⟩,n,n₁,n₂,?_⟩
  · rwa [u,t]
  rwa [w,t]

lemma interval_bound (u : Uniform D C b s) (bs : b ≤ s)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (p : Trio S T y x z)
    (o : Ordered S T h v) (lo : s ≤ m) (hi : m ≤ S.card) (a : A ⊆ T)
    (bound : ∀ q ∈ S, (E q).card ≤ M)
    (site : ∀ l ∈ A, y l = P (f l))
    (fits : ∀ l ∈ A, ∀ j ∈ A, f j = f l → x j ∈ E (x l))
    (dep : ∀ l ∈ A, (meeting A v P f y l).card ≤ H) :
    C*A.card ≤ H*(S.card^2 + C*(((2*M)^r * (Freeze.degree D)^2) * S.card)) +
      C*((A.image f).card*(2*m)) := by
  obtain ⟨_,_,g⟩ := hulls v site fits dep
  exact g.count u bs cap p o lo hi a bound

end
end OrchardRoots.Cuts

#print axioms OrchardRoots.Cuts.hulls
#print axioms OrchardRoots.Cuts.interval_bound
