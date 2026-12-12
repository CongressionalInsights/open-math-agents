import Reached

/-!
# A row with enough positions off each secant, independently of the ambient cap
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial Web
open scoped Classical
noncomputable section

variable {I ι J : Type} {A : Finset P} {S T U : Finset I}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {i j l : ι}
  {K k D L n : ℕ}
variable {anchors : J → ι → P} {Y : Finset P}

lemma ratio_at (o : Table A S x z y s)
    (room : ∀ a ∈ S, Room (x a)) (av : avoids Y n (2*K) 6) (my : ∀ a ∈ S, y a ∈ Y)
    (pre : ∀ a ∈ S, prepared x z anchors a)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (ok : ∀ a ∈ S, ¬ stuck anchors i (x a)) (w : ι → P) :
    ∃ u : ι × ι, u.1 ≠ u.2 ∧ ∃ t : ℝ,
      2*K*((sectionAt S x w).filter fun a => ¬s a u.1 = t*s a u.2).card ≤ n := by
  let T := sectionAt S x w
  have sub : T ⊆ S := filter_subset ..
  by_cases tiny : 2*K*T.card ≤ n
  · exact ⟨(i,j),ij,1,(Nat.mul_le_mul_left _ (card_filter_le ..)).trans tiny⟩
  have det : determines T y := by
    intro G hF vant
    by_contra nz
    exact tiny (av.few le_rfl G nz hF y (section_inj o w)
      (fun _ ha => my _ (sub ha)) vant)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by
    by_contra! e;rw [Nat.eq_zero_of_le_zero e,mul_zero] at tiny;omega)
  have same (b) (hb : b ∈ T) : x b = w := (mem_filter.mp hb).2
  have r : Room w := same a ha ▸ room a (sub ha)
  obtain ⟨p,q,pq,t,_,Q,nq,qd,holds⟩ :=
    row_theorem ⟨a,ha⟩ r det same (fun b hb => pre b (sub hb))
      (fun b hb => o.cell b (sub hb)) i j l ij il jl ((same a ha) ▸ ok a (sub ha))
  refine ⟨(p,q),pq,t,?_⟩
  apply av.few le_rfl Q nq (qd.trans (by omega)) y
    ((section_inj o w).mono (coe_subset.mpr (filter_subset ..)))
  · exact fun _ h => my _ (sub (mem_filter.mp h).1)
  intro b hb
  exact not_ne_iff.mp fun e => (mem_filter.mp hb).2 (holds b (mem_filter.mp hb).1 e)

def rateCost (ι : Type) [Fintype ι] (K : ℕ) := (2*K) * Fintype.card (ι × ι)

lemma ratios [Fintype ι] (o : Table A S x z y s) (hn : 0 < n) (an : A.card ≤ n)
    (mass : n^2 ≤ K*S.card) (room : ∀ a ∈ S, Room (x a))
    (av : avoids Y n (2*K) 6) (my : ∀ a ∈ S, y a ∈ Y)
    (pre : ∀ a ∈ S, prepared x z anchors a)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (ok : ∀ a ∈ S, ¬ stuck anchors i (x a)) :
    ∃ u v : ι, u ≠ v ∧ ∃ T ⊆ S, n^2 ≤ rateCost ι K * T.card ∧
      ∃ f : (ι → P) → ℝ, ∀ a ∈ T, s a u = f (x a) * s a v := by
  choose r nr f hit using ratio_at o room av my pre i j l ij il jl ok
  let kept (a : I) := s a (r (x a)).1 = f (x a) * s a (r (x a)).2
  have ds : n^2 ≤ 2*K * (S.filter kept).card := by
    apply survive x kept ((o.xn i).trans an) mass
    intro w _
    apply le_trans _ (hit w)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro a ha
    obtain ⟨h,fail⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h,by simpa only [kept,(row_mem.mp h).2] using fail⟩
  obtain ⟨u,T,ts,d,h⟩ := color (fun a => r (x a)) hn ds
  obtain ⟨a,ha⟩ := dense_nonempty hn d
  refine ⟨u.1,u.2,by rw [← h a ha]; exact nr _,T,ts.trans (filter_subset ..),d,f,?_⟩
  intro b hb
  rw [←h b hb]
  exact (mem_filter.mp (ts hb)).2

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.ratios
