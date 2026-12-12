import CutDensity

/-!
# Almost all marked lines must cut many groups in a single role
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

variable {ι : Type*} {f : Line → ι} {i : ι}

lemma cuts_mono (a : A ⊆ T) (l : Line) :
    cuts A v h y x f l ⊆ cuts T v h y x f l := by
  intro i e
  obtain ⟨d,⟨j,b,u,w,c⟩,k,t,d₁,w₁,c₁⟩ := mem_filter.mp e
  exact mem_filter.mpr ⟨image_mono f a d,⟨j,a b,u,w,c⟩,k,a t,d₁,w₁,c₁⟩

def light (T : Finset Line) (v : Line → ℝ) (h : ℝ) (y x : Line → ℝ²)
    (f : Line → ι) (H : ℕ) :=
  T.filter fun l => (cuts T v h y x f l).card ≤ H

def Expansion (K H J a r : ℕ) : Prop :=
  ∀ {S : Finset ℝ²} {T : Finset Line} {x y z : Line → ℝ²} {h : ℝ} {v : Line → ℝ},
    NonCollinearFor 5 (S : Set ℝ²) → Trio S T y x z → Ordered S T h v →
    ∀ {M : ℕ} {E : ℝ² → Finset ℝ²}, a*(M+1)^r ≤ S.card →
      (∀ q ∈ S, (E q).card ≤ M) →
      ∀ {ι : Type} (f : Line → ι), J*(T.image f).card ≤ S.card →
      (∀ l ∈ T, ∀ j ∈ T, y j = y l → f j = f l → x j ∈ E (x l)) →
      K*(light T v h y x f H).card < S.card^2

/-- The groups can vary from one pencil to the next. Each source point has
just one dictionary of allowed group partners across all the pencils. -/
theorem many_cuts (K H : ℕ) (kp : 0 < K) :
    ∃ J a r : ℕ, 0 < J ∧ 0 < a ∧ Expansion K H J a r := by
  have cp : 0 < rate K H := by unfold rate;positivity
  obtain ⟨b,s,bp,bs,r,D,u⟩ := Window.uniform _ cp
  have sp := bp.trans_le bs
  refine ⟨8*K*s,cost D (rate K H) s,r,by positivity,by unfold cost;positivity,?_⟩
  intro S T x y z h v cap p o M E big bound ι f few fits
  let A := light T v h y x f H
  have at' : A ⊆ T := filter_subset ..
  apply density_bound u bp bs cap p o at' big (f := f) _ bound
    (fun l el j ej => fits l (at' el) j (at' ej))
  · intro l el
    exact (card_le_card (cuts_mono at' l)).trans (mem_filter.mp el).2
  exact (Nat.mul_le_mul_left _ (card_le_card (image_mono f at'))).trans few

lemma Expansion.small {J a : ℕ} (e : Expansion K H J a r)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (p : Trio S T y x z) (o : Ordered S T h v)
    (big : a*(M+1)^r ≤ S.card) (bound : ∀ q ∈ S, (E q).card ≤ M)
    {γ : Type} (g : Line → γ) (few : J*(T.image g).card ≤ S.card)
    (fits : ∀ l ∈ T, ∀ j ∈ T, y j = y l → g j = g l → x j ∈ E (x l))
    (dep : ∀ l ∈ T, (cuts T v h y x g l).card ≤ H) :
    K*T.card < S.card^2 := by
  have eq : light T v h y x g H = T := filter_eq_self.mpr dep
  simpa only [eq] using e cap p o big bound g few fits

end
end OrchardRoots.Cuts

#print axioms OrchardRoots.Cuts.many_cuts
#print axioms OrchardRoots.Cuts.Expansion.small
