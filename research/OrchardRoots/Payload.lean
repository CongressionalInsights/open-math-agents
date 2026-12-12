import LocalRatio
import Regularize

/-!
# Preserving record mass on the same endpoint or pivot
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

variable {I X : Type} {S : Finset I} {f : I → X} {n B K L d : ℕ}

lemma lift_fibers {T : Finset X} (heavy : ∀ b ∈ T, n ≤ B * (sectionAt S f b).card) :
    ∃ U ⊆ S, T.card*n ≤ B * U.card ∧ ∀ a ∈ U, f a ∈ T := by
  refine ⟨S.filter fun a => f a ∈ T,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  rw [← sum_card_fiberwise_eq_card_filter,mul_sum]
  simpa only [sum_const,smul_eq_mul,sectionAt] using sum_le_sum heavy

lemma keep_heavy (f : I → X) {A : Finset X} (an : A.card ≤ n) (mem : ∀ a ∈ S, f a ∈ A)
    (mass : n^2 ≤ K*S.card) : ∃ Z : Finset X, ∃ U ⊆ S, n^2 ≤ 2*K*U.card ∧
      (∀ b ∈ Z, n ≤ 2*K*(sectionAt S f b).card) ∧ ∀ a ∈ U, f a ∈ Z := by
  have few : (S.image f).card ≤ n := (card_le_card (image_subset_iff.mpr mem)).trans an
  let keep := fun a => n ≤ 2*K*(sectionAt S f (f a)).card
  refine ⟨(S.filter keep).image f,S.filter keep,filter_subset ..,survive f keep few mass ?_,
    ?_,fun _ h => mem_image_of_mem _ h⟩
  · intro b _
    by_cases low : 2*K*(sectionAt S f b).card ≤ n
    · exact (Nat.mul_le_mul_left _ (card_filter_le ..)).trans low
    have e : ((sectionAt S f b).filter fun a => ¬keep a) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨h,no⟩ := mem_filter.mp ha
      apply no
      unfold keep
      rw [(mem_filter.mp h).2]
      omega
    simp [e]
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact (mem_filter.mp ha).2

def Held (S : Finset I) (p : I → P) (n B d : ℕ) :=
  ∃ G : Curve, G.totalDegree ≤ d ∧ ∃ T ⊆ S, n^2 ≤ B*T.card ∧ ∀ a ∈ T, Regular G (p a)

lemma Held.enlarge {p : I → P} {B' d' : ℕ} (h : Held S p n B d) (bb : B ≤ B') (dd : d ≤ d') :
    Held S p n B' d' := by
  obtain ⟨G,gd,T,ts,mass,reg⟩ := h
  exact ⟨G,gd.trans dd,T,ts,mass.trans (Nat.mul_le_mul_right _ bb),reg⟩

lemma held_of_fail {p : I → P} {Z : Finset P}
    (heavy : ∀ b ∈ Z, n ≤ B * (sectionAt S p b).card) (no : ¬ avoids Z n L d) :
    Held S p n (L*B*2^d) d := by
  unfold avoids at no
  push Not at no
  obtain ⟨F,nf,fd,many⟩ := no
  let T := Z.filter fun b => value F b = 0
  obtain ⟨U,us,u,inU⟩ := lift_fibers (T := T) (fun _ e => heavy _ (mem_filter.mp e).1)
  obtain ⟨G,gd,V,vu,v,reg⟩ := regularize p d nf fd (S := U)
    (fun _ h => (mem_filter.mp (inU _ h)).2)
  refine ⟨G,gd,V,vu.trans us,?_,reg⟩
  calc
    n^2 = n*n := by ring
    _ ≤ L*T.card*n := Nat.mul_le_mul_right _ many.le
    _ = L*(T.card*n) := by ring
    _ ≤ L*(B*(2^d*V.card)) := Nat.mul_le_mul_left _ (u.trans (Nat.mul_le_mul_left _ v))
    _ = _ := by ring

theorem endpoint_or_pivot (ι : Type) [Fintype ι] (k K : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hK : 0 < K) (m : k+3 ≤ Fintype.card ι) :
    ∃ d B N : ℕ, 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → Table A S x z y s → n^2 ≤ K*S.card →
      Held S (fun a => x a i) n B d ∨ Held S y n B 6 := by
  obtain ⟨d,L,N,lp,few⟩ := local_sparse ι k (2*(2*K)) i j l ij il jl hk (by omega) m
  refine ⟨d,max (L*(2*K)*2^d) (L*(2*(2*K))*2^6),N,lt_max_of_lt_left (by positivity),?_⟩
  intro I n A S x z y s hn an cap o mass
  let p := fun a => x a i
  obtain ⟨X,U,us,du,hx,mx⟩ := keep_heavy p an (fun _ h => o.mx _ h i) mass
  by_cases ax : avoids X n L d
  · obtain ⟨Y,V,vu,dv,hy,my⟩ := keep_heavy y an (o.sub us).my du
    have ay : ¬ avoids Y n L 6 := fun e =>
      dv.not_gt (few hn an cap ax e (fun _ h => mx _ (vu h)) my (o.sub (vu.trans us)))
    obtain ⟨G,gd,T,tu,dt,reg⟩ := (held_of_fail hy ay).enlarge (le_max_right
      (L*(2*K)*2^d) _) le_rfl
    exact Or.inr ⟨G,gd,T,tu.trans us,dt,reg⟩
  exact Or.inl ((held_of_fail hx ax).enlarge (le_max_left ..) le_rfl)

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.endpoint_or_pivot
