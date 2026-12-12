import RoomRows

/-!
# Curve capture with a room condition on only the designated endpoints
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial Web
open scoped Classical
noncomputable section

variable {I ι J : Type} {A : Finset P} {S T U : Finset I}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {i j l : ι}
  {K k D L n : ℕ}

theorem room_capture (ι : Type) [Fintype ι] (k K : ℕ)
    (hk : 0 < k) (hp : 0 < K) (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    ∃ d B N : ℕ, 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → Table A S x z y s → n^2 ≤ K*S.card →
      (∀ a ∈ S, Room (x a)) → Reached S (fun a => x a i) d n B := by
  obtain ⟨M,select⟩ := prepare ι
  obtain ⟨d,exception⟩ := exceptional_curve (Fin M) i
  let R := budget M (2*K)
  let L := rateCost ι (2*R)
  have rp : 0 < R := budget_pos _ _ (by positivity)
  have lp : 0 < L := by
    have pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    unfold L rateCost
    rw [Fintype.card_prod]
    positivity
  obtain ⟨e,B,N,base⟩ := base_of_held ι k (2*(2*R)*(2*K)*2^6) hk i j l ij il jl
  obtain ⟨P,small⟩ := Spatial.agreement_sparse k (colCost L * 3) hk
    (by unfold colCost;positivity)
  refine ⟨max e d,max B (2*R),N+P+colCost L*k+1,by omega,?_⟩
  intro I n A S x z y s big an cap o mass room
  have hn : 0 < n := by omega
  obtain ⟨Y,U,us,du,hy,my⟩ := keep_heavy y an o.my mass
  by_cases av : avoids Y n (2*(2*R)) 6
  · obtain ⟨T,tu,dt,g,pre⟩ := select hn x z du (((o.sub us).xn i).trans an)
      (((o.sub us).zn i).trans an) (o.sub us).pair
      (fun a ha => (o.cell _ (us ha)).on.perspective)
    obtain ⟨F,nf,sf,van⟩ := exception g
    rcases either_side (fun a => stuck g i (x a)) dt with
      ⟨V,vt,dv,bad⟩ | ⟨V,vt,dv,ok⟩
    · exact ⟨F,nf,sf.trans (le_max_right ..),V,vt.trans (tu.trans us),
        dv.trans (Nat.mul_le_mul_right _ (le_max_right ..)),fun a ha => van _ (bad a ha)⟩
    have vs := vt.trans (tu.trans us)
    obtain ⟨u,v,uv,W,wv,dw,f,eq⟩ := ratios (o.sub vs) hn an dv
      (fun _ h => room _ (vs h)) av (fun _ h => my _ (tu (vt h))) (fun _ h => pre _ (vt h))
      i j l ij il jl ok
    have w := o.sub (wv.trans vs)
    obtain ⟨T',tw,d',h,r⟩ := paired_ratios w hn an cap
      (show colCost L*k ≤ n by omega) dw u v uv f eq
    obtain ⟨a,b,na,nb,bound⟩ := separate (w.sub tw) hn d' u v uv f h
      (fun _ h => eq _ (tw h)) r
    exact False.elim (bound.not_gt (small n (by omega) A an cap a b (fun p _ => na p)
      (fun p _ => nb p)))
  exact (base (by omega) an cap o (held_of_fail hy av)).mono Subset.rfl
    (le_max_left ..) (le_max_left ..)

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.room_capture
