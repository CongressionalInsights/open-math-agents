import ClearPencil

/-!
# Six positions per label from a bounded set of original pivot readings
-/

namespace OrchardRoots.Recover
open Finset Motion Balance Freeze Shift Track
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)

variable {S B Y W A Z : Finset ℝ²} {T U V : Finset Sweep.Line} {l k : Sweep.Line}
  {C m M r h : ℕ} {D : Tests (Fin r)} {a : Fin r → ℝ} {p x z : ℝ²} {g : ℝ² → ℝ²}

variable {t : Fin 4 → ℝ²} {i : Fin 4}

variable {J I : Type} {R : ℝ² → Finset ℝ²}

def Static (B : Finset ℝ²) (a : J → ℝ) (g : ℝ² → ℝ²) : Prop :=
  ∀ t : B, (∀ v, preserves (points B) v → Frozen (points B) a v → v t = 0) →
    g t = ↑t

def Control (B : Finset ℝ²) (a : J → ℝ) (R : ℝ² → Finset ℝ²) : Prop :=
  (∀ p, (R p).card ≤ 6) ∧
  ∀ g, Faithful B g → Static B a g → ∀ p ∈ B, g p ∈ R p

lemma Faithful_small (s : A ⊆ B) (good : Faithful B g) : Faithful A g :=
  ⟨good.inj.mono (coe_subset.mpr s),fun _ ax _ bx ne _ px =>
    good.line_iff _ (s ax) _ (s bx) ne _ (s px)⟩

lemma Static.small (s : A ⊆ B) {a : J → ℝ} {b : I → ℝ}
    (inc : ∀ j, ∃ i, b i = a j) (good : Static B b g) : Static A a g := by
  let f : A → B := fun t => ⟨t,s t.property⟩
  intro t force
  apply good (f t)
  intro v h z
  refine force (v ∘ f) (fun i j k => h (f i) (f j) (f k)) ?_
  intro i c j ha
  obtain ⟨u,eq⟩ := inc j
  exact z (f i) c u (ha.trans eq.symm)

lemma sample_control (h : ℕ) (hp : 0 < h) :
    ∃ m₀ : ℕ, ∀ {S B Y : Finset ℝ²} {U T : Finset Sweep.Line} {l m},
      m₀ ≤ m → Core S T h m l B U → NonCollinearFor 5 (S : Set ℝ²) →
      Y ⊆ S → (∀ L ∈ U, touches Y L) →
      ∃ a : Fin (624*h) → ℝ, ∃ R, From (Y ∩ B) a ∧ Control B a R := by
  obtain ⟨N,lists⟩ := exact_lists (13*h) (by positivity)
  refine ⟨max (2*h) (h*N),?_⟩
  intro S B Y U T l m big core cap ys hit
  obtain ⟨hm,n⟩ := max_le_iff.mp big
  have bn : N ≤ B.card := Nat.le_of_mul_le_mul_left (n.trans (min_sample core)) hp
  have hit' (k) (hk : k ∈ U) : touches (Y ∩ B) k := by
    obtain ⟨q,hq,o⟩ := hit k hk
    exact ⟨q,mem_inter.mpr ⟨hq,(core.all _ hk).2 _ (ys hq) o⟩,o⟩
  obtain ⟨p,hy,_⟩ := hit' l core.here
  obtain ⟨a,f,fix⟩ := core_basis core hm (by omega) inter_subset_right ⟨p,hy⟩
  have busy : Busy B U (13*h) := by
    intro x hx
    rw [mul_assoc]
    exact core.size.trans (Nat.mul_le_mul_left _ (core.busy x hx))
  unfold touches at hit'
  choose! q mbr on using hit'
  have sub : ∀ k ∈ U, k ∈ four B := fun _ e => (core.all _ e).1
  obtain ⟨R,size,all⟩ := lists bn sub (q := q)
    (fun k hk => ⟨(mem_inter.mp (mbr k hk)).2,on k hk⟩) busy
  refine ⟨a,R,f,size,?_⟩
  intro g good st
  have fixed (k) (hk : k ∈ U) : g (q k) = q k :=
    st ⟨q k,(mem_inter.mp (mbr k hk)).2⟩ (fun v h fr => fix v h fr _ (mbr k hk))
  have c := cap.subset core.sample
  obtain ⟨L,p⟩ := placement_of_shape good c sub fixed
  exact all g L p

end
end OrchardRoots.Recover

#print axioms OrchardRoots.Recover.sample_control
