import AdaptiveApexEscapeFan

namespace OMA.S_mo_286155.ReflectingCornerEscapeFan

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg ObtuseDirectTipAim AdaptiveApex

private noncomputable def aim (q x y Y d : ℝ) : Ray := ⟨(x,y),(q*Y-x+d,Y-y)⟩

private theorem horizontal_gap {m : Mirror} {H x : ℝ} (line : base m H)
    (miss : (x,H)∉m.closedSegment) : ∃ g>0, ∀ z∈m.closedSegment, g≤|z.1-x| := by
  let low := min m.startPoint.1 m.endPoint.1
  let high := max m.startPoint.1 m.endPoint.1
  have outside : x<low ∨ high<x := by
    by_cases lo : low≤x
    · right
      by_contra! hi
      exact miss ((ObtuseCornerReduction.horizontal_closed line x).mpr ⟨lo,hi⟩)
    · exact Or.inl (lt_of_not_ge lo)
  have inside (z : Point) (hit : z∈m.closedSegment) : low≤z.1 ∧ z.1≤high := by
    have atH : z.2=H := level_at_closed_point line hit
    have same : z=(z.1,H) := Prod.ext rfl atH
    exact (ObtuseCornerReduction.horizontal_closed line z.1).mp (same ▸ hit)
  rcases outside with lo | hi
  · exact ⟨low-x,sub_pos.mpr lo,fun z hit =>
      (sub_le_sub_right (inside z hit).1 x).trans (le_abs_self _)⟩
  · refine ⟨x-high,sub_pos.mpr hi,fun z hit => ?_⟩
    have lower : x-high≤ -(z.1-x) := by linarith only [(inside z hit).2]
    exact lower.trans (neg_le_abs _)

private theorem index_values (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have values : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases values with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private theorem arrives (q x y Y d : ℝ) :
    advance (aim q x y Y d).origin (aim q x y Y d).direction 1=(q*Y+d,Y) := by
  apply Prod.ext <;> dsimp [aim,advance] <;> ring

private theorem left_clear {m : Mirror} {p q x y Y d t : ℝ}
    (line : side m p 0) (pNeg : p<0) (qPos : 0<q)
    (left : p*y<x) (right : x<q*y) (up : y<Y) (dPos : 0<d) :
    ¬ClosedContact (aim q x y Y d) m t := by
  intro hit
  have src : 0<sideValue p (aim q x y Y d).origin := sub_pos.mpr left
  have fast : 0<sideValue p (aim q x y Y d).direction := by
    change 0<q*Y-x+d-p*(Y-y)
    have rightward := (mul_lt_mul_of_pos_left up qPos).trans_le' right.le
    have lower := mul_neg_of_neg_of_pos pNeg (sub_pos.mpr up)
    linarith only [rightward,dPos,lower]
  have on := side_at_closed_point line hit.2.1
  rw [sideValue_advance] at on
  exact (add_pos src (mul_pos hit.1 fast)).ne' on

private theorem right_contact {m : Mirror} {q x y Y d t : ℝ}
    (line : side m q 0) (right : x<q*y) (dPos : 0<d)
    (hit : ClosedContact (aim q x y Y d) m t) :
    t=(q*y-x)/(q*y-x+d) ∧
      (advance (aim q x y Y d).origin (aim q x y Y d).direction t).2=
        Y-(Y-y)*d/(q*y-x+d) := by
  let D := q*y-x
  have rate : 0<D+d := add_pos (sub_pos.mpr right) dPos
  have old : sideValue q (aim q x y Y d).origin= -D := by dsimp [aim,sideValue,D]; ring
  have speed : sideValue q (aim q x y Y d).direction=D+d := by dsimp [aim,sideValue,D]; ring
  have hitRate := side_at_closed_point line hit.2.1
  rw [sideValue_advance,old,speed] at hitRate
  have timing : t=D/(D+d) := (eq_div_iff rate.ne').mpr (by linarith only [hitRate])
  refine ⟨timing,?_⟩
  change y+t*(Y-y)=Y-(Y-y)*d/(D+d)
  rw [timing]
  field_simp [rate.ne']
  ring

private theorem right_clear {m : Mirror} {q x y Y d : ℝ}
    (line : side m q 0) (right : x<q*y) (up : y<Y) (dPos : 0<d)
    {g : ℝ} (gPos : 0<g) (short : d<g*(q*y-x)/(Y-y))
    (gap : ∀ z∈m.closedSegment, g≤|z.2-Y|) :
    ∀ t, ¬ClosedContact (aim q x y Y d) m t := by
  intro t hit
  have h := (right_contact line right dPos hit).2
  have bound := (lt_div_iff₀ (sub_pos.mpr up)).mp short
  have rate := add_pos (sub_pos.mpr right) dPos
  have drift : 0<(Y-y)*d/(q*y-x+d) := div_pos (mul_pos (sub_pos.mpr up) dPos) rate
  have within : (Y-y)*d/(q*y-x+d)<g := (div_lt_iff₀ rate).mpr (by
    nlinarith only [bound,mul_pos gPos dPos])
  have outside := gap _ hit.2.1
  rw [h,show Y-(Y-y)*d/(q*y-x+d)-Y= -((Y-y)*d/(q*y-x+d)) by ring,
    abs_neg,abs_of_pos drift] at outside
  exact within.not_ge outside

private theorem near_aim_shift {m : Mirror} {q H K x y d t : ℝ}
    (line : base m H) (below : y<H) (heights : H<K)
    (hit : ClosedContact (aim q x y K d) m t) :
    t<1 ∧ (advance (aim q x y K d).origin (aim q x y K d).direction t).1-
      (x+(H-y)*(q*K-x)/(K-y))=t*d := by
  have atH := level_at_closed_point line hit.2.1
  change y+t*(K-y)=H at atH
  have up := sub_pos.mpr (below.trans heights)
  have time : t=(H-y)/(K-y) := (eq_div_iff up.ne').mpr (by linarith only [atH])
  have before : t<1 := by rw [time]; exact (div_lt_one up).mpr (by linarith only [heights])
  have xEq : (advance (aim q x y K d).origin (aim q x y K d).direction t).1-
      (x+(H-y)*(q*K-x)/(K-y))=t*d := by
    change x+t*(q*K-x+d)-(x+(H-y)*(q*K-x)/(K-y))=_
    rw [time,div_mul_eq_mul_div]
    ring
  exact ⟨before,xEq⟩

private theorem near_clear {m : Mirror} {q H K x y d : ℝ}
    (line : base m H) (below : y<H) (heights : H<K) (dPos : 0<d)
    {g : ℝ} (short : d<g)
    (gap : ∀ z∈m.closedSegment, g≤|z.1-(x+(H-y)*(q*K-x)/(K-y))|) :
    ∀ t, ¬ClosedContact (aim q x y K d) m t := by
  intro t hit
  obtain ⟨before,xEq⟩ := near_aim_shift line below heights hit
  have outside := gap _ hit.2.1
  rw [xEq,abs_of_pos (mul_pos hit.1 dPos)] at outside
  exact ((by simpa only [one_mul] using mul_lt_mul_of_pos_right before dPos : t*d<d).trans short).not_ge outside

/-- Arriving outside the right support at one cap is sufficient once
the open initial flight and its tilted contacts are clear. -/
private theorem escape_from_exterior_arrival {ms : Fin 4 → Mirror} {p q H K x y Y d : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (yPos : 0<y) (below : y<H)
    (left : p*y<x) (right : x<q*y) (level : Y=H ∨ Y=K) (dPos : 0<d)
    (rightClear : ∀ t, ¬ClosedContact (aim q x y Y d) (ms 1) t)
    (nearClear : Y=K → ∀ t, ¬ClosedContact (aim q x y Y d) (ms 2) t) :
    EscapesWithReflectingTips ms (aim q x y Y d) := by
  let r := aim q x y Y d
  let v := r.direction
  let z : Point := (q*Y+d,Y)
  have upY : y<Y := level.elim (fun eq => eq.symm ▸ below) (fun eq => eq.symm ▸ below.trans geo.heights)
  have up : 0<v.2 := sub_pos.mpr upY
  have hPos := yPos.trans below
  have rightward : q*|v.2|<v.1 := by
    rw [abs_of_pos up]
    change q*(Y-y)<q*Y-x+d
    nlinarith only [right,dPos]
  have outside : q*z.2≤z.1 := by dsimp [z]; linarith only [dPos]
  have land : advance r.origin r.direction 1=z := arrives q x y Y d
  have clearLeft (t : ℝ) : ¬ClosedContact r (ms 0) t :=
    left_clear geo.left pNeg qPos left right upY dPos
  have early (i : Fin 4) (t : ℝ) (before : t<1) : ¬ClosedContact r (ms i) t := by
    intro hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact clearLeft t hit
    · exact rightClear t hit
    · rcases level with near | far
      · have atH := level_at_closed_point geo.near hit.2.1
        change y+t*(Y-y)=H at atH
        linarith only [atH,near,mul_lt_mul_of_pos_right before (sub_pos.mpr upY)]
      · exact nearClear far t hit
    · have atK := level_at_closed_point geo.far hit.2.1
      change y+t*(Y-y)=K at atK
      have high := level.elim (fun h => h ▸ geo.heights.le) (fun h => h.le)
      linarith only [atK,high,mul_lt_mul_of_pos_right before (sub_pos.mpr upY)]
  have exterior : (z.2=H ∨ z.2=K) ∧ q*z.2≤z.1 := ⟨level,outside⟩
  by_cases contact : ∃ i, ClosedContact r (ms i) 1
  · obtain ⟨i,hit⟩ := contact
    have first : ClosedFirst ms r i 1 := ⟨hit,fun j t before => early j t before⟩
    have rebound {height : ℝ} (flat : base (ms i) height) :
        EscapesWithReflectingTips ms (afterHit r (ms i) 1) := by
      have direction := reflected_base flat v.1 v.2
      rw [Prod.eta] at direction
      have after : afterHit r (ms i) 1=(⟨z,(v.1,-v.2)⟩ : Ray) := by
        change (⟨advance r.origin r.direction 1,reflected (ms i) v⟩ : Ray)=_
        rw [land,direction]
      rw [after]
      exact ReflectingApexDrift.escape geo pNeg qPos hPos (Or.inr exterior)
        (by simpa only [abs_neg] using rightward)
    apply ObtuseDirectTipEscape.reflect_and_escape first
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact (clearLeft 1 hit).elim
    · exact (rightClear 1 hit).elim
    · exact rebound geo.near
    · exact rebound geo.far
  · apply ReflectingCornerAims.prepend_clear (T:=1) zero_le_one
    · intro i t before hit
      rcases lt_or_eq_of_le before with earlier | eq
      · exact early i t earlier hit
      · exact contact ⟨i,eq ▸ hit⟩
    · rw [land]
      exact ReflectingApexDrift.escape geo pNeg qPos hPos (Or.inr exterior) rightward

private theorem fan_of_corner_launches {ms : Fin 4 → Mirror} {q x y Y δ : ℝ}
    (up : y<Y) (positive : 0<δ)
    (rays : ∀ d∈Set.Ioo (0:ℝ) δ, EscapesWithReflectingTips ms (aim q x y Y d)) :
    EscapeFan ms (x,y) := by
  refine ⟨(q*Y-x,Y-y),(1,0),δ,positive,?_,?_⟩
  · dsimp [orientedArea]
    linarith only [up]
  · intro d hd
    have eq : (⟨(x,y),advance (q*Y-x,Y-y) (1,0) d⟩ : Ray)=aim q x y Y d := by
      simp [aim,advance]
    exact eq.symm ▸ rays d hd

/-- Missing the near right corner opens an interval of escaping rays. -/
theorem near_corner_escape_fan {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (yPos : 0<y) (below : y<H)
    (left : p*y<x) (right : x<q*y) (cornerGap : (q*H,H)∉(ms 1).closedSegment) :
    EscapeFan ms (x,y) := by
  obtain ⟨g,gPos,gap⟩ := ObtuseApexEscapeFan.height_gap geo.right cornerGap
  let δ := g*(q*y-x)/(H-y)
  have positive : 0<δ := div_pos (mul_pos gPos (sub_pos.mpr right)) (sub_pos.mpr below)
  apply fan_of_corner_launches below positive
  intro d span
  exact escape_from_exterior_arrival geo pNeg qPos yPos below left right (Or.inl rfl) span.1
    (right_clear geo.right right below span.1 gPos span.2 gap)
    (fun absurd => (geo.heights.ne absurd).elim)

private theorem escape_after_right_hit_below_far {ms : Fin 4 → Mirror} {p q H K x y d t : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (dPos : 0<d) (low : d<(K-H)*(q*y-x)/(K-y))
    {g : ℝ} (short : d<g) (farGap : ∀ z∈(ms 3).closedSegment, g≤|z.1-q*K|)
    (clearNear : ∀ s, ¬ClosedContact (aim q x y K d) (ms 2) s)
    (hit : ClosedContact (aim q x y K d) (ms 1) t) :
    EscapesWithReflectingTips ms (aim q x y K d) := by
  let r := aim q x y K d
  let B := K-y
  let D := q*y-x+d
  let z := advance r.origin r.direction t
  let w := reflected (ms 1) r.direction
  have up := below.trans geo.heights
  have bPos : 0<B := sub_pos.mpr up
  have dRate : 0<D := add_pos (sub_pos.mpr right) dPos
  have oldRate : sideValue q r.direction=D := by dsimp [r,aim,sideValue,D]; ring
  obtain ⟨time,atHeight⟩ := right_contact geo.right right dPos hit
  change z.2=K-B*d/D at atHeight
  have loss : 0<B*d/D := div_pos (mul_pos bPos dPos) dRate
  have lowRight : H<z.2 := by
    have amount := (lt_div_iff₀ bPos).mp low
    have smaller : B*d/D<K-H := (div_lt_iff₀ dRate).mpr (by
      dsimp [D] at ⊢
      nlinarith only [amount,mul_pos (sub_pos.mpr geo.heights) dPos])
    linarith only [atHeight,smaller]
  have tHi : t<1 := by
    rw [time]
    exact (div_lt_one dRate).mpr (by dsimp [D]; linarith only [dPos])
  have first : ClosedFirst ms r 1 t := by
    refine ⟨hit,?_⟩
    intro i s early contact
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact left_clear geo.left pNeg qPos left right up dPos contact
    · exact early.ne (closed_contact_time_unique contact hit)
    · exact clearNear s contact
    · have atK := level_at_closed_point geo.far contact.2.1
      change y+s*B=K at atK
      linarith only [atK,mul_lt_mul_of_pos_right (early.trans tHi) bPos]
  have qStart : sideValue q z=0 := side_at_closed_point geo.right hit.2.1
  have pStart : 0<sideValue p z := by
    have zx := sub_eq_zero.mp qStart
    have hPos : 0<z.2 := (yPos.trans below).trans lowRight
    exact sub_pos.mpr (by rw [zx]; exact
      (mul_neg_of_neg_of_pos pNeg hPos).trans (mul_pos qPos hPos))
  have qAfter : sideValue q w= -D := by dsimp only [w]; rw [own_turn geo.right,oldRate]
  let j := AcuteCapRates.kick q r.direction.1 r.direction.2
  have form : w=AcuteCapRates.turn q r.direction.1 r.direction.2 := by
    unfold w
    simpa only [Prod.eta] using AcuteCapRates.reflection geo.right r.direction.1 r.direction.2
  have kickNeg : j<0 := by
    have rhs : 2*(q*r.direction.2-r.direction.1)= -2*D := by
      unfold sideValue at oldRate
      nlinarith only [oldRate]
    unfold j AcuteCapRates.kick
    rw [rhs]
    exact div_neg_of_neg_of_pos (by linarith only [dRate]) (AcuteCapRates.denom_pos q)
  have above : B≤w.2 := by
    rw [form]
    change B≤B-q*j
    linarith only [mul_neg_of_pos_of_neg qPos kickNeg]
  have oldP : 0<sideValue p r.direction := by
    unfold sideValue at oldRate ⊢
    change 0<r.direction.1-p*B
    change r.direction.1-q*B=D at oldRate
    linarith only [oldRate,dRate,mul_pos qPos bPos,mul_neg_of_neg_of_pos pNeg bPos]
  have pAfter : 0<sideValue p w := by
    rw [form]
    change 0<r.direction.1+j-p*(B-q*j)
    change 0<r.direction.1-p*B at oldP
    nlinarith only [oldP,mul_nonneg_of_nonpos_of_nonpos kickNeg.le wide]
  have moving : w≠(0,0) :=
    fun zero => (bPos.trans_le above).ne' (congrArg Prod.snd zero)
  have tail : EscapesWithReflectingTips ms ⟨z,w⟩ := by
    refine ⟨[],_,.nil _,moving,?_⟩
    intro i s contact
    let a := advance z w s
    have alive : 0<w.2 := bPos.trans_le above
    have afterFar : z.2<a.2 := by
      change z.2<z.2+s*w.2
      linarith only [mul_pos contact.1 alive]
    rcases index_values i with rfl | rfl | rfl | rfl
    · have on := side_at_closed_point geo.left contact.2.1
      rw [sideValue_advance] at on
      exact (add_pos pStart (mul_pos contact.1 pAfter)).ne' on
    · have on := side_at_closed_point geo.right contact.2.1
      rw [sideValue_advance,qStart,qAfter,zero_add] at on
      exact (mul_neg_of_pos_of_neg contact.1 (neg_neg_of_pos dRate)).ne on
    · exact (lowRight.trans afterFar).ne' (level_at_closed_point geo.near contact.2.1)
    · have on := level_at_closed_point geo.far contact.2.1
      change a.2=K at on
      have flight : s*w.2=B*d/D := by
        change z.2+s*w.2=K at on
        linarith only [on,atHeight]
      have product : (s*D)*w.2=B*d := by
        have multiplied := congrArg (fun v : ℝ => v*D) flight
        rw [div_mul_cancel₀ _ dRate.ne'] at multiplied
        nlinarith only [multiplied]
      have extent : s*D≤d :=
        le_of_mul_le_mul_right (by
          nlinarith only [product,mul_le_mul_of_nonneg_left above (mul_pos contact.1 dRate).le]) bPos
      have edge : a.1-q*K= -(s*D) := by
        have signed : sideValue q a= -(s*D) := by
          dsimp only [a]
          rw [sideValue_advance,qStart,qAfter]
          ring
        unfold sideValue at signed
        rwa [on] at signed
      have farWall := farGap _ contact.2.1
      change g≤|a.1-q*K| at farWall
      rw [edge,abs_neg,abs_of_pos (mul_pos contact.1 dRate)] at farWall
      exact short.not_ge (farWall.trans extent)
  exact ObtuseDirectTipEscape.reflect_and_escape first tail

private theorem far_corner_fan_when_aims_clear {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (disjoint : Disjoint (ms 1).closedSegment (ms 3).closedSegment)
    {g : ℝ} (gPos : 0<g)
    (clears : ∀ d∈Set.Ioo (0:ℝ) g, ∀ t, ¬ClosedContact (aim q x y K d) (ms 2) t) :
    EscapeFan ms (x,y) := by
  have up := below.trans geo.heights
  by_cases rightCorner : (q*K,K)∈(ms 1).closedSegment
  · have farMiss : (q*K,K)∉(ms 3).closedSegment :=
      fun hit => Set.disjoint_left.mp disjoint rightCorner hit
    obtain ⟨h,hPos,farGap⟩ := horizontal_gap geo.far farMiss
    let lower := (K-H)*(q*y-x)/(K-y)
    have lowerPos : 0<lower :=
      div_pos (mul_pos (sub_pos.mpr geo.heights) (sub_pos.mpr right)) (sub_pos.mpr up)
    let δ := min g (min h lower)
    have positive : 0<δ := lt_min gPos (lt_min hPos lowerPos)
    apply fan_of_corner_launches up positive
    intro d span
    have cap := clears d ⟨span.1,span.2.trans_le (min_le_left g (min h lower))⟩
    by_cases meets : ∃ t, ClosedContact (aim q x y K d) (ms 1) t
    · obtain ⟨t,hit⟩ := meets
      have nearK := span.2.trans_le ((min_le_right g (min h lower)).trans (min_le_right h lower))
      have far := span.2.trans_le ((min_le_right g (min h lower)).trans (min_le_left h lower))
      exact escape_after_right_hit_below_far geo pNeg qPos wide yPos below left right span.1 nearK
        far farGap cap hit
    · exact escape_from_exterior_arrival geo pNeg qPos yPos below left right (Or.inr rfl)
        span.1 (fun t hit => meets ⟨t,hit⟩) (fun _ => cap)
  · obtain ⟨h,hPos,rightGap⟩ := ObtuseApexEscapeFan.height_gap geo.right rightCorner
    let r := h*(q*y-x)/(K-y)
    have rPos : 0<r := div_pos (mul_pos hPos (sub_pos.mpr right)) (sub_pos.mpr up)
    let δ := min g r
    apply fan_of_corner_launches up (show 0<δ from lt_min gPos rPos)
    intro d span
    exact escape_from_exterior_arrival geo pNeg qPos yPos below left right (Or.inr rfl) span.1
      (right_clear geo.right right up span.1 hPos (span.2.trans_le (min_le_right g r)) rightGap)
      (fun _ => clears d ⟨span.1,span.2.trans_le (min_le_left g r)⟩)

/-- Missing the near projection of the far right corner opens an
interval of escapes, even if the corner lies on either closed segment. -/
theorem far_corner_escape_fan {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (nearGap : (x+(H-y)*(q*K-x)/(K-y),H)∉(ms 2).closedSegment)
    (disjoint : Disjoint (ms 1).closedSegment (ms 3).closedSegment) :
    EscapeFan ms (x,y) := by
  obtain ⟨g,gPos,gap⟩ := horizontal_gap geo.near nearGap
  apply far_corner_fan_when_aims_clear geo pNeg qPos wide yPos below left right disjoint gPos
  intro d span
  exact near_clear geo.near below geo.heights span.1 span.2 gap

/-- The nearer mirror cannot end at the projection of the far right
corner, since all outward perturbations would pass beyond the segment. -/
theorem right_far_projection_lt_near_end_of_no_fan {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (disjoint : Disjoint (ms 1).closedSegment (ms 3).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    x+(H-y)*(q*K-x)/(K-y)<max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
  by_contra! endBefore
  apply noFan (far_corner_fan_when_aims_clear geo pNeg qPos wide yPos below left right disjoint
    (show (0:ℝ)<1 from zero_lt_one) ?_)
  intro d span t hit
  have drift := (near_aim_shift geo.near below geo.heights hit).2
  let z := advance (aim q x y K d).origin (aim q x y K d).direction t
  have pos : 0<t*d := mul_pos hit.1 span.1
  have zEq : z=(z.1,H) := Prod.ext rfl (level_at_closed_point geo.near hit.2.1)
  have member : (z.1,H)∈(ms 2).closedSegment := zEq ▸ hit.2.1
  have bound := ((ObtuseCornerReduction.horizontal_closed geo.near z.1).mp member).2.trans endBefore
  change z.1-(x+(H-y)*(q*K-x)/(K-y))=t*d at drift
  linarith only [bound,drift,pos]

/-- If the right tilted mirror starts at the near level or higher,
aiming just outside its near corner passes below the mirror. -/
theorem open_fan_below_right_near_tip {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (starts : H≤min (ms 1).startPoint.2 (ms 1).endPoint.2) :
    EscapeFan ms (x,y) := by
  apply fan_of_corner_launches below (show (0:ℝ)<1 by norm_num)
  intro d span
  apply escape_from_exterior_arrival geo pNeg qPos yPos below left right (Or.inl rfl) span.1
  · intro t hit
    have height := (right_contact geo.right right span.1 hit).2
    have extent := (ObtuseApexEscapeFan.height_range hit.2.1).1
    have positive : 0<(H-y)*d/(q*y-x+d) :=
      div_pos (mul_pos (sub_pos.mpr below) span.1) (add_pos (sub_pos.mpr right) span.1)
    rw [height] at extent
    linarith only [starts,extent,positive]
  · exact fun impossible => (geo.heights.ne impossible).elim

/-- Shooting just above the upper right tip yields an interval of
escapes when the upper tip projects beyond the near mirror. -/
theorem open_fan_over_right_upper_tip {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (nearTip : H≤max (ms 1).startPoint.2 (ms 1).endPoint.2)
    (farTip : max (ms 1).startPoint.2 (ms 1).endPoint.2<K)
    (gap : let U := max (ms 1).startPoint.2 (ms 1).endPoint.2
      max (ms 2).startPoint.1 (ms 2).endPoint.1<x+(H-y)*(q*U-x)/(U-y)) :
    EscapeFan ms (x,y) := by
  let U := max (ms 1).startPoint.2 (ms 1).endPoint.2
  let M := max (ms 2).startPoint.1 (ms 2).endPoint.1
  let D := q*y-x
  let d₀ := D*(K-U)/(U-y)
  let ρ := (H-y)/(K-y)
  let c := x+(H-y)*(q*U-x)/(U-y)
  have rightPos : 0<D := sub_pos.mpr right
  have tipDen : 0<U-y := sub_pos.mpr (below.trans_le nearTip)
  have farDen : 0<K-y := sub_pos.mpr (below.trans geo.heights)
  have dPos : 0<d₀ := div_pos (mul_pos rightPos (sub_pos.mpr farTip)) tipDen
  have rhoPos : 0<ρ := div_pos (sub_pos.mpr below) farDen
  have shadow : x+ρ*(q*K-x+d₀)=c := by
    dsimp only [ρ,d₀,c,D]
    field_simp [farDen.ne',tipDen.ne']
    ring
  let δ := min d₀ ((c-M)/ρ)
  have δPos : 0<δ := lt_min dPos (div_pos (sub_pos.mpr gap) rhoPos)
  refine ⟨(q*K-x+d₀,K-y),(-1,0),δ,δPos,?_,?_⟩
  · dsimp [orientedArea]
    linarith only [farDen]
  · intro e span
    let d := d₀-e
    have positive : 0<d := sub_pos.mpr (span.2.trans_le (min_le_left _ _))
    have dLt : d<d₀ := sub_lt_self _ span.1
    have rightClear (t : ℝ) : ¬ClosedContact (aim q x y K d) (ms 1) t := by
      intro hit
      have height := (right_contact geo.right right positive hit).2
      have extent := (ObtuseApexEscapeFan.height_range hit.2.1).2
      have clock : d₀*(U-y)=D*(K-U) := div_mul_cancel₀ _ tipDen.ne'
      have high : (K-y)*d/(D+d)<K-U := by
        apply (div_lt_iff₀ (add_pos rightPos positive)).mpr
        nlinarith only [mul_lt_mul_of_pos_right dLt tipDen,clock]
      rw [height] at extent
      linarith only [extent,high]
    have nearClear (t : ℝ) : ¬ClosedContact (aim q x y K d) (ms 2) t := by
      intro hit
      have level := level_at_closed_point geo.near hit.2.1
      change y+t*(K-y)=H at level
      have time : t=ρ := (eq_div_iff farDen.ne').mpr (by linarith only [level])
      have land : advance (aim q x y K d).origin (aim q x y K d).direction t=
          (x+ρ*(q*K-x+d),H) := Prod.ext (by rw [time]; rfl) level
      have bound := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp
        (land ▸ hit.2.1)).2
      have limit := (lt_div_iff₀ rhoPos).mp (span.2.trans_le (min_le_right _ _))
      change x+ρ*(q*K-x+d)≤M at bound
      change e*ρ<c-M at limit
      dsimp [d] at bound
      nlinarith only [bound,limit,shadow]
    have escapes := escape_from_exterior_arrival geo pNeg qPos yPos below left right
      (Or.inr rfl) positive rightClear (fun _ => nearClear)
    have dir : (⟨(x,y),advance (q*K-x+d₀,K-y) (-1,0) e⟩ : Ray)=aim q x y K d := by
      apply ray_eq
      · rfl
      · apply Prod.ext <;> dsimp [advance,aim,d] <;> ring
    exact dir.symm ▸ escapes

private theorem right_required {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (yPos : 0<y) (below : y<H)
    (wide : 1+p*q≤0) (left : p*y<x) (right : x<q*y)
    (disjoint : Disjoint (ms 1).closedSegment (ms 3).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    (q*H,H)∈(ms 1).closedSegment ∧
      (x+(H-y)*(q*K-x)/(K-y),H)∈(ms 2).closedSegment := by
  constructor
  · by_contra gap
    exact noFan (near_corner_escape_fan geo pNeg qPos yPos below left right gap)
  · by_contra gap
    exact noFan (far_corner_escape_fan geo pNeg qPos wide yPos below left right gap disjoint)

open ObtuseApexAllSpans (swap reindex_escape)

theorem flipped_layout {ms : Fin 4 → Mirror} {p q H K : ℝ} (geo : Layout ms p q H K) :
    Layout (fun i => ObtuseCornerReduction.flip.mirror (ms (swap i))) (-q) (-p) H K :=
  ⟨ObtuseCornerReduction.flip_line geo.right,ObtuseCornerReduction.flip_line geo.left,
    ObtuseCornerReduction.flip_base geo.near,ObtuseCornerReduction.flip_base geo.far,geo.heights⟩

theorem flipped_disjoint {ms : Fin 4 → Mirror}
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∀ i j, i≠j → Disjoint (ObtuseCornerReduction.flip.mirror (ms (swap i))).closedSegment
      (ObtuseCornerReduction.flip.mirror (ms (swap j))).closedSegment := by
  have injective : ∀ i j : Fin 4, swap i=swap j → i=j := by decide
  intro i j different
  exact (MirrorFrame.map_disjoint ObtuseCornerReduction.flip _ _).mpr
    (disjoint (swap i) (swap j) (fun same => different (injective i j same)))

/-- Horizontal reflection and the exchange of the tilted mirrors
preserve an affine interval of escape directions. -/
theorem unflip_fan {ms : Fin 4 → Mirror} {x y : ℝ}
    (fan : EscapeFan (fun i => ObtuseCornerReduction.flip.mirror (ms (swap i))) (-x,y)) :
    EscapeFan ms (x,y) := by
  let flip := ObtuseCornerReduction.flip
  obtain ⟨a,b,δ,positive,noncollinear,escape⟩ := fan
  let original (v : Point) : Point := (-v.1,v.2)
  refine ⟨original a,original b,δ,positive,?_,?_⟩
  · have area : orientedArea (original a) (original b) = -orientedArea a b := by
      dsimp [orientedArea,original]
      ring
    rw [area]
    exact neg_ne_zero.mpr noncollinear
  · intro u hu
    apply (MirrorTipFrame.map_tip_escape_iff flip ms _).mp
    have mapped : flip.ray ⟨(x,y),advance (original a) (original b) u⟩ =
        (⟨(-x,y),advance a b u⟩ : Ray) := by
      unfold MirrorFrame.Frame.ray
      rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_vector]
      apply ray_eq
      · rfl
      · apply Prod.ext
        · dsimp [advance,original]
          ring
        · rfl
    rw [mapped]
    exact reindex_escape (escape u hu)

/-- Both projected far corners must lie strictly in the nearer
mirror's horizontal extent in any layout without an escape fan. -/
theorem near_far_projection_bounds_of_no_fan {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    min (ms 2).startPoint.1 (ms 2).endPoint.1<x+(H-y)*(p*K-x)/(K-y) ∧
      x+(H-y)*(q*K-x)/(K-y)<max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
  let flip := ObtuseCornerReduction.flip
  let scene (i : Fin 4) := flip.mirror (ms (swap i))
  have reflection := right_far_projection_lt_near_end_of_no_fan (flipped_layout geo)
    (neg_lt_zero.mpr qPos) (neg_pos.mpr pNeg) (by nlinarith only [wide]) yPos below
    (by linarith only [right]) (by linarith only [left])
    (flipped_disjoint disjoint 1 3 (by decide))
    (fun fan => noFan (unflip_fan fan))
  have flippedEnd : max (scene 2).startPoint.1 (scene 2).endPoint.1 =
      -min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    change max (flip.point (ms 2).startPoint).1 (flip.point (ms 2).endPoint).1=_
    simp only [flip,ObtuseCornerReduction.flip_point,max_neg_neg]
  have low : min (ms 2).startPoint.1 (ms 2).endPoint.1<
      x+(H-y)*(p*K-x)/(K-y) := by
    change -x+(H-y)*((-p)*K-(-x))/(K-y)<max (scene 2).startPoint.1 (scene 2).endPoint.1
      at reflection
    rw [flippedEnd] at reflection
    have equal : -x+(H-y)*((-p)*K-(-x))/(K-y)=
        -(x+(H-y)*(p*K-x)/(K-y)) := by ring
    rwa [equal,neg_lt_neg_iff] at reflection
  have high := right_far_projection_lt_near_end_of_no_fan geo pNeg qPos wide yPos below
    left right (disjoint 1 3 (by decide)) noFan
  exact ⟨low,high⟩

/-- Without an open fan, the left mirror reaches its near corner and
both far-corner projections lie on the near horizontal mirror. -/
theorem corners_of_no_fan {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (yPos : 0<y) (below : y<H)
    (wide : 1+p*q≤0) (left : p*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    (p*H,H)∈(ms 0).closedSegment ∧
    (x+(H-y)*(p*K-x)/(K-y),H)∈(ms 2).closedSegment ∧
    (x+(H-y)*(q*K-x)/(K-y),H)∈(ms 2).closedSegment := by
  let flip := ObtuseCornerReduction.flip
  let scene (i : Fin 4) := flip.mirror (ms (swap i))
  have layout : Layout scene (-q) (-p) H K := flipped_layout geo
  have noFlippedFan : ¬EscapeFan scene (-x,y) := fun fan => noFan (unflip_fan fan)
  have flippedDisjoint : Disjoint (scene 1).closedSegment (scene 3).closedSegment :=
    flipped_disjoint disjoint 1 3 (by decide)
  obtain ⟨leftCorner,leftAim⟩ := right_required layout (neg_lt_zero.mpr qPos)
    (neg_pos.mpr pNeg) yPos below (by nlinarith only [wide])
    (by nlinarith only [right]) (by nlinarith only [left]) flippedDisjoint noFlippedFan
  have rightAim := (right_required geo pNeg qPos yPos below wide left right
    (disjoint 1 3 (by decide)) noFan).2
  refine ⟨?_,?_,rightAim⟩
  · apply (MirrorFrame.map_closedSegment flip _ (ms 0)).mp
    rw [ObtuseCornerReduction.flip_point]
    simpa [scene,swap,neg_mul] using leftCorner
  · apply (MirrorFrame.map_closedSegment flip _ (ms 2)).mp
    rw [ObtuseCornerReduction.flip_point]
    have eq : -(x+(H-y)*(p*K-x)/(K-y))=-x+(H-y)*((-p)*K-(-x))/(K-y) := by ring
    dsimp only
    rw [eq]
    exact leftAim

private theorem open_fan_of_corner_span {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 35≤k) (qPos : 0<q) (qHi : q≤1)
    (wide : 1+(-k)*q≤0) (yLo : 0<y) (yBelow : y<1)
    (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearSpanFromAims : -q*y<x → x<y →
      (x+(1-y)*((-k)*K-x)/(K-y),1)∈(ms 2).closedSegment →
      (x+(1-y)*(q*K-x)/(K-y),1)∈(ms 2).closedSegment →
      ∀ a∈Set.Icc (nearRadiusFloor k x-k) (-1/3:ℝ), (a,1)∈(ms 2).closedSegment) :
    EscapeFan ms (x,y) := by
  have kPos : 0<k := by linarith only [large]
  have wide' : 1≤k*q := by nlinarith only [wide]
  by_cases direct : x≤ObtuseDirectApexRegion.sourceCutoff k q*y
  · exact open_fan_of_direct_cutoff geo kPos qPos wide' yLo yBelow left right apex
      (disjoint 0 1 (by decide)) direct
  · have center : -q*y<x :=
      (mul_lt_mul_of_pos_right (ObtuseDirectApexRegion.negative_right_slope_below_cutoff
        kPos wide') yLo).trans (lt_of_not_ge direct)
    have factor := mul_le_mul_of_nonneg_right qHi yLo.le
    have xLo : -y≤x := by linarith only [center,factor]
    have xHi : x<y := by linarith only [right,factor]
    by_contra noFan
    obtain ⟨nearLeft,leftAim,rightAim⟩ := corners_of_no_fan geo (neg_neg_of_pos kPos)
      qPos yLo yBelow wide left right disjoint noFan
    have atLeft : (-k,1)∈(ms 0).closedSegment := by simpa using nearLeft
    have span := nearSpanFromAims center xHi leftAim rightAim
    exact noFan (open_fan_large_tilt_with_spans geo large qPos qHi xLo xHi yLo yBelow right
      (left_interval apex atLeft) span (disjoint 0 1 (by decide)))

/-- The large-tilt region admits an open fan for arbitrary segment lengths. -/
theorem open_fan_large_tilt_triangle_normalized {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 35≤k) (qPos : 0<q) (qHi : q≤1)
    (wide : 1+(-k)*q≤0) (yLo : 0<y) (yBelow : y<1)
    (coverage : K≤1+2*(1-y) ∨ y≤2/3) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) :=
  open_fan_of_corner_span geo large qPos qHi wide yLo yBelow left right apex disjoint
    (fun center xHi l r => near_span_from_corner_aims geo (by linarith only [large])
      qPos qHi yBelow xHi center coverage left right l r)

/-- Under the actual corner-projection bounds, no separate restriction on
the source height or on the separation of the horizontal mirrors is needed. -/
theorem open_fan_large_tilt_of_corner_bounds_normalized {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 35≤k) (qPos : 0<q) (qHi : q≤1)
    (wide : 1+(-k)*q≤0) (yLo : 0<y) (yBelow : y<1)
    (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (leftBound : (K-1)/(K-y)*(x+k*y)≤nearRadiusFloor k x)
    (rightBound : (-1/3:ℝ)≤q+(K-1)/(K-y)*(x-q*y)) :
    EscapeFan ms (x,y) := by
  apply open_fan_of_corner_span geo large qPos qHi wide yLo yBelow left right apex disjoint
  intro _ _ leftAim rightAim a ha
  have den : K-y≠0 := (sub_pos.mpr (yBelow.trans geo.heights)).ne'
  have l : x+(1-y)*((-k)*K-x)/(K-y)=-k+(K-1)/(K-y)*(x+k*y) := by
    field_simp [den]
    ring
  have r : x+(1-y)*(q*K-x)/(K-y)=q+(K-1)/(K-y)*(x-q*y) := by
    field_simp [den]
    ring
  have low := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp leftAim).1
  have high := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp rightAim).2
  rw [l] at low
  rw [r] at high
  exact (ObtuseCornerReduction.horizontal_closed geo.near _).mpr
    ⟨by linarith only [low,leftBound,ha.1], by linarith only [high,rightBound,ha.2]⟩

#print axioms near_corner_escape_fan
#print axioms far_corner_escape_fan
#print axioms corners_of_no_fan
#print axioms open_fan_large_tilt_triangle_normalized
#print axioms open_fan_large_tilt_of_corner_bounds_normalized

#print axioms near_far_projection_bounds_of_no_fan

end OMA.S_mo_286155.ReflectingCornerEscapeFan
