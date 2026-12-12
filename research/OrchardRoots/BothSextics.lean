import SingularSextic

/-!
# Two independent endpoint motions with one mark fixed force curves on both endpoints
-/

namespace OrchardRoots.Fixed
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {A : Finset P} {E U : Finset (P × P)} {k n C R H : ℕ}
  {x z a : P} {s : P → P → ℝ} {u v g h : P → P}
lemma half_of_dense {I : Type} {T : Finset I} (f : I → Prop) (mass : n^2 ≤ C*T.card) :
    ∃ U ⊆ T, n^2 ≤ 2*C*U.card ∧ ((∀ e ∈ U, f e) ∨ (∀ e ∈ U, ¬ f e)) := by
  rw [←card_filter_add_card_filter_not (s := T) f,mul_add] at mass
  by_cases q : n^2 ≤ 2*C*(T.filter f).card
  · exact ⟨_,filter_subset ..,q,Or.inl (fun _ h => (mem_filter.mp h).2)⟩
  refine ⟨T.filter fun i => ¬f i,filter_subset ..,?_,Or.inr (fun _ h => (mem_filter.mp h).2)⟩
  rw [mul_assoc] at q ⊢
  omega

lemma reverse_size : (E.image Prod.swap).card = E.card :=
  card_image_of_injective _ (fun _ _ h => by simpa using congrArg Prod.swap h)

/-- The two endpoint roles need not be disjoint. Distinct chords need not use
distinct pivot marks or distinct carrier lines. -/
theorem both_sextics (k C : ℕ) (hk : 0 < k) (cp : 0 < C) :
    ∃ D N : ℕ, 0 < D ∧
      ∀ {A : Finset P} {E : Finset (P × P)} {s : P → P → ℝ} {n : ℕ}
        {u v g h : P → P}, N ≤ n → A.card ≤ n → Capped A k → Chords A E s →
        Two E s u v g h → Full E u v → n^2 ≤ C*E.card →
        ∃ V ⊆ E, n^2 ≤ D*V.card ∧ ∃ F G : Curve, F ≠ 0 ∧ G ≠ 0 ∧
          F.totalDegree ≤ 6 ∧ G.totalDegree ≤ 6 ∧
          ∀ e ∈ V, value F e.1 = 0 ∧ value G e.2 = 0 := by
  obtain ⟨K,N,kp,first⟩ := column_sextic k C hk cp
  obtain ⟨D,M,dp,second⟩ := column_sextic k (2*(2*K)) hk (by positivity)
  obtain ⟨J,sparse⟩ := singular_sparse k (2*(2*K)) hk (by positivity)
  refine ⟨max D (2*K),max N (max M J),lt_max_of_lt_left dp,?_⟩
  intro A E s n u v g h big an cap d o f mass
  obtain ⟨sn,more⟩ := max_le_iff.mp big
  obtain ⟨sm,sj⟩ := max_le_iff.mp more
  obtain ⟨U,us,q,G,ng,gd,zero⟩ := first sn an cap d o f mass
  obtain ⟨B,bs,b,a⟩ := half_of_dense (fun e => value G e.1 = 0) q
  have be := bs.trans us
  rcases a with onG|off
  · exact ⟨B,be,b.trans (Nat.mul_le_mul_right _ (le_max_right ..)),G,G,ng,ng,gd,gd,
      fun e he => ⟨onG _ he,zero _ (bs he)⟩⟩
  obtain ⟨T,ts,t,e⟩ := half_of_dense (fun e => wedge (g e.2) (h e.2) = 0) b
  have te := ts.trans be
  have dt := d.sub te
  have ot := o.sub te
  rcases e with bad|reg
  · exact (t.not_gt (sparse sj an cap dt ot (f.sub te) gd
      (fun _ l => off _ (ts l)) (fun _ l => zero _ (bs (ts l))) bad)).elim
  have ff : Full (T.image Prod.swap) g h := by
    intro e he
    obtain ⟨l,hl,rfl⟩ := mem_image.mp he
    exact reg _ hl
  obtain ⟨W,ws,w,F,nf,fd,van⟩ := second sm an cap dt.swap (ot.swap dt) ff
    (by rwa [reverse_size])
  refine ⟨W.image Prod.swap,?_,by rw [reverse_size];exact w.trans (Nat.mul_le_mul_right _ (le_max_left ..)),F,G,nf,ng,fd,gd,?_⟩
  · intro e he
    obtain ⟨l,hl,rfl⟩ := mem_image.mp he
    exact te (flipped (ws hl))
  intro e he
  obtain ⟨l,hl,rfl⟩ := mem_image.mp he
  exact ⟨van _ hl,zero _ (bs (ts (flipped (ws hl))))⟩

end
end OrchardRoots.Fixed

#print axioms OrchardRoots.Fixed.both_sextics
