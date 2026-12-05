import ObtuseDirectApexRegion

namespace OMA.S_mo_286155.ObtuseApexEscapeFan

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg ObtuseDirectTipAim

noncomputable def aimedAtAxis (x y u : ℝ) : Ray := ⟨(x,y),(u-x,-y)⟩

theorem height_range {m : Mirror} {z : Point} (hit : z∈m.closedSegment) :
    min m.startPoint.2 m.endPoint.2≤z.2 ∧ z.2≤max m.startPoint.2 m.endPoint.2 := by
  obtain ⟨a,aLo,aHi,land⟩ := hit
  let lo := min m.startPoint.2 m.endPoint.2
  let hi := max m.startPoint.2 m.endPoint.2
  have height : z.2=(1-a)*m.startPoint.2+a*m.endPoint.2 := by
    rw [land]
    dsimp [advance,Mirror.tangent]
    ring
  have lower := add_le_add
    (mul_le_mul_of_nonneg_left (min_le_left m.startPoint.2 m.endPoint.2) (sub_nonneg.mpr aHi))
    (mul_le_mul_of_nonneg_left (min_le_right m.startPoint.2 m.endPoint.2) aLo)
  have upper := add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left m.startPoint.2 m.endPoint.2) (sub_nonneg.mpr aHi))
    (mul_le_mul_of_nonneg_left (le_max_right m.startPoint.2 m.endPoint.2) aLo)
  exact ⟨by nlinarith only [height,lower],by nlinarith only [height,upper]⟩

/-- A missed point of a tilted support has a positive gap, measured
in height, from the entire closed segment. -/
theorem height_gap {m : Mirror} {q Y : ℝ} (line : side m q 0)
    (miss : (q*Y,Y)∉m.closedSegment) : ∃ g>0, ∀ z∈m.closedSegment, g≤|z.2-Y| := by
  by_cases lower : Y<min m.startPoint.2 m.endPoint.2
  · refine ⟨min m.startPoint.2 m.endPoint.2-Y,sub_pos.mpr lower,fun z hit => ?_⟩
    exact (sub_le_sub_right (height_range hit).1 Y).trans (le_abs_self _)
  · have upper : max m.startPoint.2 m.endPoint.2<Y := by
      by_contra! contains
      exact miss (ObtuseDirectTipEscape.tilted_closed line (le_of_not_gt lower) contains)
    refine ⟨Y-max m.startPoint.2 m.endPoint.2,sub_pos.mpr upper,fun z hit => ?_⟩
    have bound : Y-max m.startPoint.2 m.endPoint.2≤ -(z.2-Y) := by
      linarith only [(height_range hit).2]
    exact bound.trans (neg_le_abs _)

theorem right_height_gap {m : Mirror} {q : ℝ} (line : side m q 0)
    (miss : (0,0)∉m.closedSegment) : ∃ g>0, ∀ z∈m.closedSegment, g≤|z.2| := by
  simpa only [mul_zero,sub_zero] using height_gap (Y:=0) line (by simpa only [mul_zero] using miss)

private theorem cap_clear {m : Mirror} {x y u t H : ℝ} (line : base m H)
    (yPos : 0<y) (below : y<H) : ¬ClosedContact (aimedAtAxis x y u) m t := by
  intro hit
  have atH : (advance (x,y) (u-x,-y) t).2=H := level_at_closed_point line hit.2.1
  change y+t*(-y)=H at atH
  linarith only [atH,below,mul_pos hit.1 yPos]

private theorem crossing_height {m : Mirror} {p x y u t : ℝ}
    (line : side m p 0) (hit : ClosedContact (aimedAtAxis x y u) m t) :
    (advance (x,y) (u-x,-y) t).2*(u-(x-p*y))=y*u := by
  have on := side_at_closed_point line hit.2.1
  dsimp [aimedAtAxis] at on
  rw [sideValue_advance] at on
  have linear : (x-p*y)+t*(u-(x-p*y))=0 := by
    unfold sideValue at on
    linarith only [on]
  change (y+t*(-y))*(u-(x-p*y))=y*u
  nlinarith only [congrArg (fun a : ℝ => y*a) linear]

theorem right_clear_below_endpoint {m : Mirror} {q x y d : ℝ}
    (line : side m q 0) (positive : 0<d-(x-q*y))
    (gap : y*d<min m.startPoint.2 m.endPoint.2*(d-(x-q*y))) :
    ∀ t, ¬ClosedContact (aimedAtAxis x y d) m t := by
  intro t hit
  have relation := crossing_height line hit
  have endpoint := (height_range hit.2.1).1
  have bound := mul_le_mul_of_nonneg_right endpoint positive.le
  change min m.startPoint.2 m.endPoint.2*(d-(x-q*y))≤
    (advance (x,y) (d-x,-y) t).2*(d-(x-q*y)) at bound
  linarith only [bound,relation,gap]

private theorem left_side_of_tip {m : Mirror}
    (tip : (0,0)=m.startPoint ∨ (0,0)=m.endPoint) :
    (∀ z∈m.closedSegment, 0≤z.2) ∨ (∀ z∈m.closedSegment, z.2≤0) := by
  rcases tip with atStart | atEnd
  · have atZero : m.startPoint.2=0 := (congrArg Prod.snd atStart).symm
    by_cases rest : 0≤m.endPoint.2
    · left
      intro z hz
      simpa only [atZero,min_eq_left rest] using (height_range hz).1
    · right
      intro z hz
      simpa only [atZero,max_eq_left (le_of_not_ge rest)] using (height_range hz).2
  · have atZero : m.endPoint.2=0 := (congrArg Prod.snd atEnd).symm
    by_cases rest : 0≤m.startPoint.2
    · left
      intro z hz
      simpa only [atZero,min_eq_right rest] using (height_range hz).1
    · right
      intro z hz
      simpa only [atZero,max_eq_right (le_of_not_ge rest)] using (height_range hz).2

private theorem support_gap_launches {m : Mirror} {p x y : ℝ}
    (line : side m p 0) (yPos : 0<y) (start : x-p*y≠0) (miss : (0,0)∉m.closedSegment) :
    ∃ η>0, ∀ u t, |u|<η → ¬ClosedContact (aimedAtAxis x y u) m t := by
  let S := x-p*y
  let B := |S|
  obtain ⟨g,gPos,gap⟩ := right_height_gap line miss
  have bPos : 0<B := abs_pos.mpr start
  let η := min (B/2) (g*B/(2*y))
  refine ⟨η,lt_min (half_pos bPos) (div_pos (mul_pos gPos bPos) (by linarith only [yPos])),?_⟩
  intro u t near contact
  let h := (advance (x,y) (u-x,-y) t).2
  have large : g≤|h| := gap _ contact.2.1
  have relation : h*(u-S)=y*u := crossing_height line contact
  have rightBound : η≤B/2 := min_le_left _ _
  have gapBound : η≤g*B/(2*y) := min_le_right _ _
  have angle := abs_add_le u (-(u-S))
  rw [show u+ -(u-S)=S by ring,abs_neg] at angle
  have margin : B/2 < |u-S| := by dsimp [B] at *; linarith only [angle,near,rightBound]
  have bounds : |h| * |u-S|=y*|u| := by
    have eq := congrArg abs relation
    simpa only [abs_mul,abs_of_pos yPos] using eq
  have conflict : y*|u|<g*B/2 := by
    have l := (lt_div_iff₀ (show 0<2*y by linarith only [yPos])).mp (near.trans_le gapBound)
    nlinarith only [l]
  have lower := (mul_le_mul_of_nonneg_left margin.le gPos.le).trans
    (mul_le_mul_of_nonneg_right large (abs_nonneg _))
  nlinarith only [bounds,lower,conflict]

private theorem right_gap_launches {m : Mirror} {q x y : ℝ}
    (line : side m q 0) (yPos : 0<y) (right : x<q*y) (miss : (0,0)∉m.closedSegment) :
    ∃ η>0, ∀ u t, |u|<η → ¬ClosedContact (aimedAtAxis x y u) m t :=
  support_gap_launches line yPos (sub_ne_zero.mpr right.ne) miss

private theorem tip_gap_launches {m : Mirror} {p x y : ℝ}
    (line : side m p 0) (yPos : 0<y)
    (tip : (0,0)=m.startPoint ∨ (0,0)=m.endPoint) :
    ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ ∀ d∈Set.Ioo (0:ℝ) (|x-p*y|/2),
      ∀ t, ¬ClosedContact (aimedAtAxis x y (σ*d)) m t := by
  let S := x-p*y
  let τ : ℝ := if 0<S then 1 else -1
  have τSign : τ=1 ∨ τ= -1 := by unfold τ; split <;> simp
  have τAbs : τ*S=|S| := by
    dsimp [τ]
    split
    · simp [abs_of_pos ‹0<S›]
    · simp [abs_of_nonpos (le_of_not_gt ‹¬0<S›)]
  obtain ⟨ε, εSign, segment⟩ :
      ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧ ∀ z∈m.closedSegment, 0≤ε*z.2 := by
    rcases left_side_of_tip tip with upper | lower
    · exact ⟨1,Or.inl rfl,fun z hz => by simpa only [one_mul] using upper z hz⟩
    · exact ⟨-1,Or.inr rfl,fun z hz => by simpa only [neg_one_mul,neg_nonneg] using lower z hz⟩
  let σ := τ*ε
  have sign : σ=1 ∨ σ= -1 := by
    rcases τSign with t | t <;> rcases εSign with e | e <;> simp [σ,t,e]
  refine ⟨σ,sign,?_⟩
  intro d hd t hit
  let h := (advance (x,y) (σ*d-x,-y) t).2
  have sides : 0≤ε*h := segment _ hit.2.1
  have relation : h*(σ*d-S)=y*(σ*d) := crossing_height line hit
  have τBound : τ*(σ*d)≤d := by
    rcases τSign with t | t <;> rcases εSign with e | e <;> simp [σ,t,e,hd.1.le]
  have negRate : τ*(σ*d-S)≤0 := by
    have distance : d < |S|/2 := hd.2
    nlinarith only [τBound,τAbs,distance,abs_nonneg S]
  have conflict := mul_nonpos_of_nonneg_of_nonpos sides negRate
  have product : (ε*h)*(τ*(σ*d-S))=σ*(h*(σ*d-S)) := by dsimp [σ]; ring
  have square : σ*σ=1 := by rcases sign with t | t <;> simp [t]
  have cancel : σ*(y*(σ*d))=y*d := by
    nlinarith only [congrArg (fun a : ℝ => a*y*d) square]
  rw [product,relation,cancel] at conflict
  exact (mul_pos yPos hd.1).not_ge conflict

/-- A launch cone with an angular interval cleared on both tilted
supports clears all four segments. -/
private theorem join_support_fans {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (yPos : 0<y) (below : y<H)
    {σ a b : ℝ} (aPos : 0<a) (bPos : 0<b)
    (noLeft : ∀ d∈Set.Ioo (0:ℝ) a, ∀ t, ¬ClosedContact (aimedAtAxis x y (σ*d)) (ms 0) t)
    (noRight : ∀ d∈Set.Ioo (0:ℝ) b, ∀ t, ¬ClosedContact (aimedAtAxis x y (σ*d)) (ms 1) t) :
    ∃ δ>0, ∀ d∈Set.Ioo (0:ℝ) δ, ∀ i t, ¬ClosedContact (aimedAtAxis x y (σ*d)) (ms i) t := by
  refine ⟨min a b,lt_min aPos bPos,?_⟩
  intro d hd i t
  have choices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have values : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases values with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  rcases choices with rfl | rfl | rfl | rfl
  · exact noLeft d ⟨hd.1,hd.2.trans_le (min_le_left _ _)⟩ t
  · exact noRight d ⟨hd.1,hd.2.trans_le (min_le_right _ _)⟩ t
  · exact cap_clear geo.near yPos below
  · exact cap_clear geo.far yPos (below.trans geo.heights)

/-- If the apex is a left tip, an entire open interval of downward
launches on its free side avoids all four closed segments. -/
theorem free_fan_at_apex_tip {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (yPos : 0<y) (below : y<H)
    (left : p*y<x) (right : x<q*y)
    (tip : (0,0)=(ms 0).startPoint ∨ (0,0)=(ms 0).endPoint)
    (otherMisses : (0,0)∉(ms 1).closedSegment) :
    ∃ δ>0, ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      ∀ d∈Set.Ioo (0:ℝ) δ, ∀ i t, ¬ClosedContact (aimedAtAxis x y (σ*d)) (ms i) t := by
  have pRate := sub_ne_zero.mpr left.ne'
  obtain ⟨σ,sign,clearTip⟩ := tip_gap_launches geo.left yPos tip
  obtain ⟨η,ηPos,clearOther⟩ := right_gap_launches geo.right yPos right otherMisses
  have noRight (d : ℝ) (hd : d∈Set.Ioo (0:ℝ) η) (t : ℝ) :
      ¬ClosedContact (aimedAtAxis x y (σ*d)) (ms 1) t := by
    apply clearOther
    rcases sign with rfl | rfl <;> simpa [abs_of_pos hd.1] using hd.2
  obtain ⟨δ,positive,clear⟩ := join_support_fans geo yPos below
    (half_pos (abs_pos.mpr pRate)) ηPos clearTip noRight
  exact ⟨δ,positive,σ,sign,clear⟩

theorem free_fan_at_right_apex_tip {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (yPos : 0<y) (below : y<H)
    (left : p*y<x) (right : x<q*y)
    (tip : (0,0)=(ms 1).startPoint ∨ (0,0)=(ms 1).endPoint)
    (otherMisses : (0,0)∉(ms 0).closedSegment) :
    ∃ δ>0, ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      ∀ d∈Set.Ioo (0:ℝ) δ, ∀ i t, ¬ClosedContact (aimedAtAxis x y (σ*d)) (ms i) t := by
  have qRate := sub_ne_zero.mpr right.ne
  obtain ⟨σ,sign,clearTip⟩ := tip_gap_launches geo.right yPos tip
  obtain ⟨η,ηPos,clearOther⟩ := support_gap_launches geo.left yPos (sub_ne_zero.mpr left.ne') otherMisses
  have noLeft (d : ℝ) (hd : d∈Set.Ioo (0:ℝ) η) (t : ℝ) :
      ¬ClosedContact (aimedAtAxis x y (σ*d)) (ms 0) t := by
    apply clearOther
    rcases sign with rfl | rfl <;> simpa [abs_of_pos hd.1] using hd.2
  obtain ⟨δ,positive,clear⟩ := join_support_fans geo yPos below
    ηPos (half_pos (abs_pos.mpr qRate)) noLeft clearTip
  exact ⟨δ,positive,σ,sign,clear⟩

theorem open_escape_fan_at_apex_tip {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (yPos : 0<y) (below : y<H)
    (left : p*y<x) (right : x<q*y)
    (tip : (0,0)=(ms 0).startPoint ∨ (0,0)=(ms 0).endPoint)
    (disjoint : Disjoint (ms 0).closedSegment (ms 1).closedSegment) :
    ∃ δ>0, ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      ∀ d∈Set.Ioo (0:ℝ) δ, EscapesWithReflectingTips ms (aimedAtAxis x y (σ*d)) := by
  have otherMisses : (0,0)∉(ms 1).closedSegment := fun hit =>
    Set.disjoint_left.mp disjoint (target_of_tip tip) hit
  obtain ⟨δ,positive,σ,sign,clear⟩ := free_fan_at_apex_tip geo yPos below left right tip otherMisses
  refine ⟨δ,positive,σ,sign,fun d hd => ⟨[],_,.nil _,?_,clear d hd⟩⟩
  intro equal
  have yEq := congrArg Prod.snd equal
  change -y=0 at yEq
  linarith only [yPos,yEq]

/-- A displaced descending aim escapes when its below-apex contact
either misses the mirror or reflects outward. -/
theorem escape_cropped_axis_aim {ms : Fin 4 → Mirror} {k q H K x y S d : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (hPos : 0<H) (yPos : 0<y) (left : (-k)*y<x)
    (nonnegative : 0≤S) (before : S<1) (crop : y+S*(-y)≤K)
    (uPos : 0<d) (dPos : 0<x-(-k)*y-d)
    (outward : x-d<ObtuseDirectApexRegion.sourceCutoff k q*y)
    (clearRight : ∀ t, ¬ClosedContact (aimedAtAxis x y d) (ms 1) t)
    (clearNear : ∀ t, let v := aimedAtAxis x y d
      ¬ClosedContact ⟨advance v.origin v.direction S,v.direction⟩ (ms 2) t) :
    let v := aimedAtAxis x y d
    EscapesWithReflectingTips ms ⟨advance v.origin v.direction S,v.direction⟩ := by
  let P := x-(-k)*y
  let m := ms 0
  have pPos : 0<P := sub_pos.mpr left
  have dRate : 0<P-d := dPos
  let v := aimedAtAxis x y d
  let r : Ray := ⟨advance v.origin v.direction S,v.direction⟩
  let T := P/(P-d)
  let z := advance v.origin v.direction T
  have tLarge : 1<T := (lt_div_iff₀ dRate).mpr (by linarith only [uPos])
  have tPos : 0<T-S := sub_pos.mpr (before.trans tLarge)
  have position (t : ℝ) : advance r.origin r.direction t=
      advance v.origin v.direction (S+t) := by
    apply Prod.ext <;> dsimp [r,advance] <;> ring
  have landed : advance r.origin r.direction (T-S)=z := by
    rw [position,show S+(T-S)=T by ring]
  have travel : T*(P-d)=P := div_mul_cancel₀ _ dRate.ne'
  have initialRate : sideValue (-k) r.direction=d-P := by
    dsimp [sideValue,r,v,aimedAtAxis,P]
    ring
  have onLeft : sideValue (-k) z=0 := by
    change sideValue (-k) (advance v.origin v.direction T)=0
    rw [sideValue_advance,show sideValue (-k) v.direction=d-P from initialRate]
    change P+T*(d-P)=0
    linarith only [travel]
  have height : z.2= -(y*d/(P-d)) := by
    change y+T*(-y)= -(y*d/(P-d))
    dsimp only [T]
    field_simp [dRate.ne']
    ring
  have descends : z.2<0 := by rw [height]; exact neg_neg_of_pos (div_pos (mul_pos yPos uPos) dRate)
  have indices (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have values : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases values with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  have leftTime {t : ℝ} (hit : ClosedContact r m t) : t=T-S := by
    have on := side_at_closed_point geo.left hit.2.1
    rw [position,sideValue_advance,show sideValue (-k) v.direction=d-P from initialRate] at on
    change P+(S+t)*(d-P)=0 at on
    apply mul_right_cancel₀ dRate.ne'
    nlinarith only [on,travel]
  have clearOther (i : Fin 4) (different : i≠0) (t : ℝ) : ¬ClosedContact r (ms i) t := by
    intro hit
    rcases indices i with rfl | rfl | rfl | rfl
    · exact different rfl
    · have actual : ClosedContact v (ms 1) (S+t) :=
        ⟨add_pos_of_nonneg_of_pos nonnegative hit.1,position t ▸ hit.2.1,hit.2.2⟩
      exact clearRight _ actual
    · exact clearNear t hit
    · have level := level_at_closed_point geo.far hit.2.1
      rw [position] at level
      change y+(S+t)*(-y)=K at level
      nlinarith only [level,crop,mul_pos hit.1 yPos]
  by_cases present : z∈m.closedSegment
  · have leftContact : ClosedContact r m (T-S) := by
      refine ⟨tPos,landed.symm ▸ present,transverse_to_tilt geo.left ?_⟩
      rw [initialRate]
      linarith only [dRate]
    have first : ClosedFirst ms r 0 (T-S) := by
      refine ⟨leftContact,?_⟩
      intro i t early hit
      by_cases isLeft : i=0
      · subst i
        exact early.ne (leftTime hit)
      · exact clearOther i isLeft t hit
    let a := afterHit r m (T-S)
    have awayLeft : 0<sideValue (-k) a.direction := by
      change 0<sideValue (-k) (reflected m r.direction)
      rw [own_turn geo.left,initialRate]
      linarith only [dRate]
    have awayRight : 0<sideValue q a.direction := by
      change 0<sideValue q (reflected m (d-x,-y))
      rw [←neg_sub x d]
      have positive : 0<k*k-1+2*k*q := by nlinarith only [wide,sq_nonneg k]
      have equation := ObtuseDirectApexRegion.right_rate_formula (q:=q) (x:=x-d) (y:=y) geo.left
      have cut : (x-d)*(k*k-1+2*k*q)<(2*k-q*(k*k-1))*y := by
        apply (lt_div_iff₀ positive).mp
        simpa only [ObtuseDirectApexRegion.sourceCutoff,div_mul_eq_mul_div] using outward
      apply pos_of_mul_pos_left _ (AcuteCapRates.denom_pos k).le
      rw [equation]
      nlinarith only [cut]
    have aOn : sideValue (-k) a.origin=0 := by
      change sideValue (-k) (advance r.origin r.direction (T-S))=0
      rwa [landed]
    have aBelow : a.origin.2<0 := by
      change (advance r.origin r.direction (T-S)).2<0
      rwa [landed]
    exact ObtuseDirectTipEscape.reflect_and_escape first
      (ReflectingApexDrift.escape_from_lower_left geo (neg_neg_of_pos kPos) qPos
        hPos aOn aBelow awayLeft awayRight)

  · refine ⟨[],r,.nil _,fun still => yPos.ne' (neg_eq_zero.mp (congrArg Prod.snd still)),?_⟩
    intro i t hit
    by_cases isLeft : i=0
    · subst i
      exact present (landed ▸ leftTime hit ▸ hit.2.1)
    · exact clearOther i isLeft t hit

/-- An aim from a virtual source may start anywhere on its descending
line at or below the near height and before reaching apex level. -/
theorem open_escape_fan_of_cropped_cutoff {ms : Fin 4 → Mirror} {k q H K x y S : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (hPos : 0<H) (yPos : 0<y) (left : (-k)*y<x) (right : x<q*y)
    (nonnegative : 0≤S) (before : S<1) (crop : y+S*(-y)≤H)
    (apex : (0,0)∈(ms 0).closedSegment)
    (interiorBelow : min (ms 0).startPoint.2 (ms 0).endPoint.2<0)
    (disjoint : Disjoint (ms 0).closedSegment (ms 1).closedSegment)
    (source : x≤ObtuseDirectApexRegion.sourceCutoff k q*y) :
    ∃ δ>0, ∀ d∈Set.Ioo (0:ℝ) δ,
      let v := aimedAtAxis x y d
      EscapesWithReflectingTips ms ⟨advance v.origin v.direction S,v.direction⟩ := by
  let P := x-(-k)*y
  let m := ms 0
  let ℓ := -min m.startPoint.2 m.endPoint.2
  have room : 0<ℓ := neg_pos.mpr interiorBelow
  have pPos : 0<P := sub_pos.mpr left
  have misses : (0,0)∉(ms 1).closedSegment := fun hit => Set.disjoint_left.mp disjoint apex hit
  obtain ⟨η,ηPos,rightClear⟩ := right_gap_launches geo.right yPos right misses
  let δ := min (P/2) (min η (ℓ*P/(2*y)))
  have δPos : 0<δ := lt_min (half_pos pPos)
    (lt_min ηPos (div_pos (mul_pos room pPos) (by linarith only [yPos])))
  have nearLeft : δ≤P/2 := min_le_left _ _
  have nearRight : δ≤η := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨δ,δPos,?_⟩
  intro d hd
  have uPos : 0<d := hd.1
  have uHi : d<δ := hd.2
  have dPos : 0<P-d := by linarith only [pPos,uHi,nearLeft]
  refine escape_cropped_axis_aim geo kPos qPos wide hPos yPos left nonnegative before
    (crop.trans geo.heights.le) uPos dPos (by linarith only [source,uPos])
    (fun t => rightClear d t (by rw [abs_of_pos uPos]; exact uHi.trans_le nearRight)) ?_
  intro t
  dsimp only
  intro hit
  have level := level_at_closed_point geo.near hit.2.1
  change y+S*(-y)+t*(-y)=H at level
  linarith only [level,crop,mul_pos hit.1 yPos]

/-- The entire direct-shot cutoff also has an open interval of nearby
escaping directions, including sources on the cutoff. -/
theorem open_escape_fan_of_cutoff {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : Disjoint (ms 0).closedSegment (ms 1).closedSegment)
    (source : x≤ObtuseDirectApexRegion.sourceCutoff k q*y) :
    ∃ δ>0, ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      ∀ d∈Set.Ioo (0:ℝ) δ, EscapesWithReflectingTips ms (aimedAtAxis x y (σ*d)) := by
  let m := ms 0
  let ℓ := -min m.startPoint.2 m.endPoint.2
  by_cases room : 0<ℓ
  · obtain ⟨δ,positive,escape⟩ := open_escape_fan_of_cropped_cutoff geo kPos qPos wide
      (yPos.trans below) yPos left right (S:=0) le_rfl zero_lt_one
      (by simpa using below.le) apex (neg_pos.mp room) disjoint source
    refine ⟨δ,positive,1,Or.inl rfl,fun d hd => ?_⟩
    simpa [aimedAtAxis,advance] using escape d hd
  · have zero : min m.startPoint.2 m.endPoint.2=0 := by
      have upper := (height_range apex).1
      linarith only [upper,le_of_not_gt room]
    have tip : (0,0)=m.startPoint ∨ (0,0)=m.endPoint := by
      rcases le_total m.startPoint.2 m.endPoint.2 with increasing | decreasing
      · rw [min_eq_left increasing] at zero
        have z : (ms 0).startPoint.2=0 := zero
        exact Or.inl (Prod.ext (by simpa [m,z] using geo.left.1.symm) zero.symm)
      · rw [min_eq_right decreasing] at zero
        have z : (ms 0).endPoint.2=0 := zero
        exact Or.inr (Prod.ext (by simpa [m,z] using geo.left.2.symm) zero.symm)
    exact open_escape_fan_at_apex_tip geo yPos below left right tip disjoint

theorem tip_of_closed_not_interior {m : Mirror} {z : Point}
    (closed : z∈m.closedSegment) (outside : z∉m.reflectingSegment) :
    z=m.startPoint ∨ z=m.endPoint := by
  obtain ⟨t,low,high,point⟩ := closed
  by_cases atStart : t=0
  · left
    rw [atStart] at point
    simpa [advance] using point
  by_cases atEnd : t=1
  · right
    rw [atEnd] at point
    have endPoint : advance m.startPoint m.tangent 1=m.endPoint := by
      apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring
    exact point.trans endPoint
  exact (outside ⟨t,lt_of_le_of_ne low (fun eq => atStart eq.symm),lt_of_le_of_ne high atEnd,point⟩).elim

theorem tilted_reflecting_of_height_bounds {m : Mirror} {p h : ℝ}
    (line : side m p 0) (lo : min m.startPoint.2 m.endPoint.2<h)
    (hi : h<max m.startPoint.2 m.endPoint.2) : (p*h,h)∈m.reflectingSegment := by
  have closed := ObtuseDirectTipEscape.tilted_closed line lo.le hi.le
  by_contra misses
  rcases tip_of_closed_not_interior closed misses with atStart | atEnd
  · have height : h=m.startPoint.2 := congrArg Prod.snd atStart
    rcases le_total m.startPoint.2 m.endPoint.2 with order | order
    · rw [min_eq_left order,height] at lo
      exact lt_irrefl _ lo
    · rw [max_eq_left order,height] at hi
      exact lt_irrefl _ hi
  · have height : h=m.endPoint.2 := congrArg Prod.snd atEnd
    rcases le_total m.startPoint.2 m.endPoint.2 with order | order
    · rw [max_eq_right order,height] at hi
      exact lt_irrefl _ hi
    · rw [min_eq_right order,height] at lo
      exact lt_irrefl _ lo

/-- A trap requires the apex in the relative interior of a tilted
mirror. In the other cases an open interval escapes without reflection. -/
theorem open_escape_fan_of_apex_not_interior {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (yPos : 0<y) (below : y<H)
    (left : p*y<x) (right : x<q*y)
    (leftInterior : (0,0)∉(ms 0).reflectingSegment)
    (rightInterior : (0,0)∉(ms 1).reflectingSegment)
    (disjoint : Disjoint (ms 0).closedSegment (ms 1).closedSegment) :
    ∃ δ>0, ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ ∀ d∈Set.Ioo (0:ℝ) δ,
      EscapesWithReflectingTips ms (aimedAtAxis x y (σ*d)) ∧ Escapes ms (aimedAtAxis x y (σ*d)) := by
  have clear : ∃ δ>0, ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      ∀ d∈Set.Ioo (0:ℝ) δ, ∀ i t, ¬ClosedContact (aimedAtAxis x y (σ*d)) (ms i) t := by
    by_cases leftClosed : (0,0)∈(ms 0).closedSegment
    · have rightMiss : (0,0)∉(ms 1).closedSegment :=
        fun hit => Set.disjoint_left.mp disjoint leftClosed hit
      exact free_fan_at_apex_tip geo yPos below left right
        (tip_of_closed_not_interior leftClosed leftInterior) rightMiss
    by_cases rightClosed : (0,0)∈(ms 1).closedSegment
    · exact free_fan_at_right_apex_tip geo yPos below left right
        (tip_of_closed_not_interior rightClosed rightInterior) leftClosed
    obtain ⟨a,aPos,aClear⟩ := support_gap_launches geo.left yPos (sub_ne_zero.mpr left.ne') leftClosed
    obtain ⟨b,bPos,bClear⟩ := right_gap_launches geo.right yPos right rightClosed
    have noLeft (d : ℝ) (hd : d∈Set.Ioo (0:ℝ) a) (t : ℝ) :
        ¬ClosedContact (aimedAtAxis x y (1*d)) (ms 0) t := by
      apply aClear
      simpa only [one_mul,abs_of_pos hd.1] using hd.2
    have noRight (d : ℝ) (hd : d∈Set.Ioo (0:ℝ) b) (t : ℝ) :
        ¬ClosedContact (aimedAtAxis x y (1*d)) (ms 1) t := by
      apply bClear
      simpa only [one_mul,abs_of_pos hd.1] using hd.2
    obtain ⟨δ,positive,clears⟩ := join_support_fans geo yPos below aPos bPos noLeft noRight
    exact ⟨δ,positive,1,Or.inl rfl,clears⟩
  obtain ⟨δ,positive,σ,sign,misses⟩ := clear
  refine ⟨δ,positive,σ,sign,fun d hd => ?_⟩
  have moving : (aimedAtAxis x y (σ*d)).direction≠(0,0) := by
    intro h
    have vert := congrArg Prod.snd h
    change -y=0 at vert
    linarith only [vert,yPos]
  exact ⟨⟨[],_,.nil _,moving,misses d hd⟩,
    .free _ moving (fun i t hit => misses d hd i t (closed_contact_of_hit hit))⟩

#print axioms free_fan_at_apex_tip
#print axioms open_escape_fan_at_apex_tip
#print axioms open_escape_fan_of_cutoff
#print axioms open_escape_fan_of_apex_not_interior

end OMA.S_mo_286155.ObtuseApexEscapeFan
