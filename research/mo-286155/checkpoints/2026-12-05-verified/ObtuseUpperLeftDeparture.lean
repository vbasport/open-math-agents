import MirrorInteriorLeg
import ObtuseReflectingEndpointNeighborhood

namespace OMA.S_mo_286155.ObtuseUpperLeftDeparture

open TrapezoidBase ObtuseWedgePhase ObtuseDirectTipAim MirrorInteriorLeg
open MirrorTipConventions MirrorEndpointEvents ReflectingBranchCertificate
open MirrorClearPath MirrorEndpointPerturbation MirrorSlopeSigns MirrorFrame
open ObtuseReflectingEndpointNeighborhood

private theorem both_escape_of_clear {n : ℕ} {ms : Fin n → Mirror} {r : Ray}
    (moving : r.direction≠(0,0)) (clear : ∀ i t, ¬ClosedContact r (ms i) t) :
    EscapesWithReflectingTips ms r ∧ Escapes ms r := by
  exact ⟨⟨[],r,.nil _,moving,clear⟩,.free _ moving (fun i t hit => clear i t (closed_contact_of_hit hit))⟩

private theorem both_escape_if_contacts_continue {n : ℕ} {ms : Fin n → Mirror} {r : Ray}
    (moving : r.direction≠(0,0)) (continuation : ∀ i t, ClosedContact r (ms i) t →
      EscapesWithReflectingTips ms (afterHit r (ms i) t) ∧ Escapes ms (afterHit r (ms i) t)) :
    EscapesWithReflectingTips ms r ∧ Escapes ms r := by
  constructor
  · exact escape_if_every_first_continuation_escapes moving (fun i t first => (continuation i t first.1).1)
  · rcases next_contact ms r with ⟨i,t,first⟩ | clear
    · exact .bounce _ _ _ first.1 first.2 (continuation i t (closed_contact_of_hit first.1)).2
    · exact .free _ moving clear

private theorem clear_below_left {ms : Fin 4 → Mirror} {k q H K : ℝ} {r : Ray}
    (geo : Layout ms (-k) q H K) (qPos : 0<q) (capHigh : 0<H)
    (below : r.origin.2<0) (down : r.direction.2<0) (east : 0<r.origin.1) (eastward : 0<r.direction.1)
    (onLeft : sideValue (-k) r.origin=0) (away : 0<sideValue (-k) r.direction) :
    EscapesWithReflectingTips ms r ∧ Escapes ms r := by
  have moving : r.direction≠(0,0) := fun eq => down.ne (congrArg Prod.snd eq)
  apply both_escape_of_clear moving
  intro i t contact
  let z := advance r.origin r.direction t
  have lower : z.2<0 := by
    change r.origin.2+t*r.direction.2<0
    linarith only [below,mul_neg_of_pos_of_neg contact.1 down]
  rcases index_values i with rfl | rfl | rfl | rfl
  · have line := side_at_closed_point geo.left contact.2.1
    rw [sideValue_advance,onLeft,zero_add] at line
    exact (mul_pos contact.1 away).ne' line
  · have positive : 0<z.1 := by
      change 0<r.origin.1+t*r.direction.1
      exact add_pos east (mul_pos contact.1 eastward)
    have onRight : z.1=q*z.2 := sub_eq_zero.mp (side_at_closed_point geo.right contact.2.1)
    exact positive.not_gt (onRight.symm ▸ mul_neg_of_pos_of_neg qPos lower)
  · exact lower.not_ge ((level_at_closed_point geo.near contact.2.1).symm ▸ capHigh.le)
  · exact lower.not_ge ((level_at_closed_point geo.far contact.2.1).symm ▸ (capHigh.trans geo.heights).le)

private theorem left_reflection_continues {ms : Fin 4 → Mirror} {k q H K : ℝ} {b : Ray} {s : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (capHigh : 0<H)
    (opens : k*k-1≤2*k*q)
    (initialHeight : 0<b.origin.2) (initialEast : 0<b.origin.1)
    (bDown : b.direction.2<0) (fast : q*(-b.direction.2)<b.direction.1)
    (contact : ClosedContact b (ms 0) s) :
    EscapesWithReflectingTips ms (afterHit b (ms 0) s) ∧ Escapes ms (afterHit b (ms 0) s) := by
  let c := afterHit b (ms 0) s
  have bEast : 0<b.direction.1 := (mul_pos qPos (neg_pos.mpr bDown)).trans fast
  have atLeft : sideValue (-k) c.origin=0 := side_at_closed_point geo.left contact.2.1
  have cx : 0<c.origin.1 := by
    change 0<b.origin.1+s*b.direction.1
    exact add_pos initialEast (mul_pos contact.1 bEast)
  have cy : c.origin.2<0 := by
    dsimp only [sideValue] at atLeft
    by_contra! opposite
    nlinarith only [atLeft,cx,mul_nonneg kPos.le opposite]
  have bLeft : 0<sideValue (-k) b.origin := by
    dsimp only [sideValue]
    linarith only [initialEast,mul_pos kPos initialHeight]
  have toward : sideValue (-k) b.direction<0 := by
    have law := sideValue_advance (-k) b.origin b.direction s
    change sideValue (-k) c.origin=sideValue (-k) b.origin+s*sideValue (-k) b.direction at law
    rw [atLeft] at law
    by_contra! nonneg
    linarith only [law,bLeft,mul_nonneg contact.1.le nonneg]
  have away : 0<sideValue (-k) c.direction := by
    change 0<sideValue (-k) (reflected (ms 0) b.direction)
    rw [own_turn geo.left]
    exact neg_pos.mpr toward
  have form := AcuteCapRates.reflection geo.left b.direction.1 b.direction.2
  rw [Prod.eta] at form
  have eastward : 0<c.direction.1 := by
    change 0<(reflected (ms 0) b.direction).1
    rw [form]
    apply add_pos bEast
    apply div_pos _ (AcuteCapRates.denom_pos (-k))
    dsimp only [sideValue] at toward
    linarith only [toward]
  have vert : c.direction.2=(AcuteCapRates.turn (-k) b.direction.1 b.direction.2).2 := congrArg Prod.snd form
  have bend : c.direction.2*(1+k*k)=(k*k-1)*(-b.direction.2)-2*k*b.direction.1 := by
    have kick := AcuteCapRates.kick_eq (-k) b.direction.1 b.direction.2
    rw [vert]
    dsimp only [AcuteCapRates.turn]
    nlinarith only [congrArg (fun z : ℝ => k*z) kick]
  have down : c.direction.2<0 := by
    apply neg_of_mul_neg_left _ (AcuteCapRates.denom_pos k).le
    rw [bend]
    nlinarith only [mul_le_mul_of_nonneg_right opens (neg_nonneg.mpr bDown.le),
      mul_lt_mul_of_pos_left fast (show 0<2*k by positivity)]
  exact clear_below_left geo qPos capHigh cy down cx eastward atLeft away

private theorem eastward_descent_continues {ms : Fin 4 → Mirror} {k q H K : ℝ} {r : Ray}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (capHigh : 0<H)
    (opens : k*k-1≤2*k*q)
    (heightPos : 0<r.origin.2) (underFar : r.origin.2≤K)
    (east : q*r.origin.2<r.origin.1) (down : r.direction.2<0)
    (fast : q*(-r.direction.2)<r.direction.1)
    (near : ∀ t, ClosedContact r (ms 2) t →
      EscapesWithReflectingTips ms (afterHit r (ms 2) t) ∧ Escapes ms (afterHit r (ms 2) t)) :
    EscapesWithReflectingTips ms r ∧ Escapes ms r := by
  have eastMotion := (mul_pos qPos (neg_pos.mpr down)).trans fast
  have eastOrigin := (mul_pos qPos heightPos).trans east
  apply both_escape_if_contacts_continue (fun eq => down.ne (congrArg Prod.snd eq))
  intro i t hit
  let z := advance r.origin r.direction t
  have zEast : r.origin.1<z.1 := by
    change r.origin.1<r.origin.1+t*r.direction.1
    linarith only [mul_pos hit.1 eastMotion]
  have zLower : z.2<r.origin.2 := by
    change r.origin.2+t*r.direction.2<r.origin.2
    linarith only [mul_neg_of_pos_of_neg hit.1 down]
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact left_reflection_continues geo kPos qPos capHigh opens heightPos eastOrigin down fast hit
  · have onRight := sub_eq_zero.mp (side_at_closed_point geo.right hit.2.1)
    exact ((mul_lt_mul_of_pos_left zLower qPos).trans (east.trans zEast)).ne onRight.symm |>.elim
  · exact near t hit
  · exact ((zLower.trans_le underFar).ne (level_at_closed_point geo.far hit.2.1)).elim

private theorem eastward_ascent_continues {ms : Fin 4 → Mirror} {k q H K : ℝ} {r : Ray}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q)
    (left : 0≤sideValue (-k) r.origin) (right : 0≤sideValue q r.origin)
    (up : 0<r.direction.2) (fast : q*r.direction.2<r.direction.1)
    (atCap : ∀ i, (i=2 ∨ i=3) → ∀ t, ClosedContact r (ms i) t →
      q*(advance r.origin r.direction t).2<(advance r.origin r.direction t).1 →
      EscapesWithReflectingTips ms (afterHit r (ms i) t) ∧ Escapes ms (afterHit r (ms i) t)) :
    EscapesWithReflectingTips ms r ∧ Escapes ms r := by
  have east := (mul_pos qPos up).trans fast
  have leftward : 0<sideValue (-k) r.direction := by
    dsimp only [sideValue]
    linarith only [east,mul_pos kPos up]
  have rightward : 0<sideValue q r.direction := sub_pos.mpr fast
  apply both_escape_if_contacts_continue (fun eq => up.ne' (congrArg Prod.snd eq))
  intro i s hit
  have beyond : 0<sideValue q (advance r.origin r.direction s) := by
    rw [sideValue_advance]
    exact add_pos_of_nonneg_of_pos right (mul_pos hit.1 rightward)
  have hEast : q*(advance r.origin r.direction s).2<(advance r.origin r.direction s).1 :=
    sub_pos.mp beyond
  rcases index_values i with rfl | rfl | rfl | rfl
  · have eq := side_at_closed_point geo.left hit.2.1
    rw [sideValue_advance] at eq
    exact ((add_pos_of_nonneg_of_pos left (mul_pos hit.1 leftward)).ne' eq).elim
  · exact (beyond.ne' (side_at_closed_point geo.right hit.2.1)).elim
  · exact atCap 2 (.inl rfl) s hit hEast
  · exact atCap 3 (.inr rfl) s hit hEast

private theorem flat_hit_state {m : Mirror} {A B x U V t : ℝ} (line : base m B) (nonzero : V≠0)
    (hit : ClosedContact ⟨(x,A),(U,V)⟩ m t) :
    afterHit ⟨(x,A),(U,V)⟩ m t=⟨(x+(B-A)/V*U,B),(U,-V)⟩ := by
  have level : A+t*V=B := level_at_closed_point line hit.2.1
  have time : t=(B-A)/V := (eq_div_iff nonzero).mpr (by linarith only [level])
  change (⟨advance (x,A) (U,V) t,reflected m (U,V)⟩ : Ray)=_
  rw [reflected_base line]
  congr 1
  exact Prod.ext (by change x+t*U=x+(B-A)/V*U; rw [time]) level

private theorem x_le_endpoint {m : Mirror} {H : ℝ} (line : base m H)
    {z : Point} (hit : z∈m.closedSegment) : z.1≤max m.startPoint.1 m.endPoint.1 := by
  have level := level_at_closed_point line hit
  have atHeight : (z.1,H)∈m.closedSegment := by rw [←level,Prod.eta]; exact hit
  exact ((ObtuseCornerReduction.horizontal_closed line z.1).mp atHeight).2

private theorem eastward_cap_channel {ms : Fin 4 → Mirror} {k q H K U V : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (capHigh : 0<H)
    (opens : k*k-1≤2*k*q)
    (vPos : 0<V) (fast : q*V<U) :
    ∀ x, q*K<x → EscapesWithReflectingTips ms ⟨(x,K),(U,-V)⟩ ∧ Escapes ms ⟨(x,K),(U,-V)⟩ := by
  let edge : ℝ := max (max (ms 2).startPoint.1 (ms 2).endPoint.1) (max (ms 3).startPoint.1 (ms 3).endPoint.1)
  let step : ℝ := (K-H)/V*U
  have uPos := (mul_pos qPos vPos).trans fast
  have advancePos : 0<step := mul_pos (div_pos (sub_pos.mpr geo.heights) vPos) uPos
  have stepSpeed : q*(K-H)<step := by
    dsimp only [step]
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ vPos).mpr
    nlinarith only [mul_lt_mul_of_pos_left fast (sub_pos.mpr geo.heights)]
  have returns : ∀ (n : ℕ) (x : ℝ), edge≤x+(n:ℝ)*step →
      (q*H<x → EscapesWithReflectingTips ms ⟨(x,H),(U,V)⟩ ∧ Escapes ms ⟨(x,H),(U,V)⟩) ∧
      (q*K<x → EscapesWithReflectingTips ms ⟨(x,K),(U,-V)⟩ ∧ Escapes ms ⟨(x,K),(U,-V)⟩) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x budget
      have next (onCap : x+step≤edge) : ∃ m<n, edge≤x+step+(m:ℝ)*step := by
        cases n with
        | zero =>
          norm_num at budget
          exact (by linarith only [budget,onCap,advancePos] : False).elim
        | succ m =>
          exact ⟨m,Nat.lt_succ_self m,by push_cast at budget; nlinarith only [budget]⟩
      constructor
      · intro atEast
        have left : 0≤sideValue (-k) (x,H) := by
          dsimp only [sideValue]
          linarith only [atEast,mul_pos qPos capHigh,mul_pos kPos capHigh]
        apply eastward_ascent_continues geo kPos qPos left (sub_nonneg.mpr atEast.le) vPos fast
        intro i cap t hit _
        rcases cap with rfl | rfl
        · have level : H+t*V=H := level_at_closed_point geo.near hit.2.1
          exact (by linarith only [level,mul_pos hit.1 vPos] : False).elim
        · have nextRay := flat_hit_state geo.far vPos.ne' hit
          have landed : x+step≤edge := by
            have bound : (afterHit ⟨(x,H),(U,V)⟩ (ms 3) t).origin.1≤edge :=
              (x_le_endpoint geo.far hit.2.1).trans (le_max_right _ _)
            rwa [nextRay] at bound
          obtain ⟨m,early,more⟩ := next landed
          rw [nextRay]
          exact (ih m early (x+step) more).2 (by linarith only [atEast,stepSpeed])
      · intro atEast
        have down : -V<0 := neg_neg_of_pos vPos
        apply eastward_descent_continues geo kPos qPos capHigh opens (capHigh.trans geo.heights)
          le_rfl atEast down (by simpa using fast)
        intro t hit
        have nextRay := flat_hit_state geo.near down.ne hit
        have shift : (H-K)/(-V)*U=step := by
          dsimp only [step]
          rw [show H-K= -(K-H) by ring,neg_div_neg_eq]
        rw [shift,neg_neg] at nextRay
        have landed : x+step≤edge := by
          have bound : (afterHit ⟨(x,K),(U,-V)⟩ (ms 2) t).origin.1≤edge :=
            (x_le_endpoint geo.near hit.2.1).trans (le_max_left _ _)
          rwa [nextRay] at bound
        obtain ⟨m,early,more⟩ := next landed
        rw [nextRay]
        exact (ih m early (x+step) more).1
          (by linarith only [atEast,mul_lt_mul_of_pos_left geo.heights qPos,advancePos])
  intro x east
  obtain ⟨n,large⟩ := exists_nat_gt ((edge-x)/step)
  have enough := (div_lt_iff₀ advancePos).mp large
  exact (returns n x (by linarith only [enough])).2 east

/-- An upward departure east of the right tilt and moving outward escapes
under both tip rules. The horizontal mirrors may have arbitrary finite
spans. Any extra horizontal reflections advance the ray to the right. -/
theorem both_escape_from_closed_east_side {ms : Fin 4 → Mirror} {k q H K : ℝ} {r : Ray}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (capHigh : 0<H)
    (opens : k*k-1≤2*k*q)
    (left : 0≤sideValue (-k) r.origin) (right : 0≤sideValue q r.origin)
    (up : 0<r.direction.2) (fast : q*r.direction.2<r.direction.1) :
    EscapesWithReflectingTips ms r ∧ Escapes ms r := by
  apply eastward_ascent_continues geo kPos qPos left right up fast
  intro i cap t hit east
  let b := afterHit r (ms i) t
  have descends (height : ℝ) (line : base (ms i) height) :
      b.origin.2=height ∧ b.direction=(r.direction.1,-r.direction.2) := by
    have flip := reflected_base line r.direction.1 r.direction.2
    rw [Prod.eta] at flip
    exact ⟨level_at_closed_point line hit.2.1,flip⟩
  rcases cap with rfl | rfl
  · obtain ⟨height,velocity⟩ := descends H geo.near
    have down : b.direction.2<0 := by rw [velocity]; exact neg_neg_of_pos up
    apply eastward_descent_continues geo kPos qPos capHigh opens
      (height.symm ▸ capHigh) (height.symm ▸ geo.heights.le) east down
    · rw [velocity]; simpa using fast
    · intro s lower
      have level := level_at_closed_point geo.near lower.2.1
      change b.origin.2+s*b.direction.2=H at level
      exact (by linarith only [level,height,mul_neg_of_pos_of_neg lower.1 down] : False).elim
  · obtain ⟨height,velocity⟩ := descends K geo.far
    have level : b.origin=(b.origin.1,K) := Prod.ext rfl height
    have ray : b=⟨(b.origin.1,K),(r.direction.1,-r.direction.2)⟩ :=
      congrArg₂ Ray.mk level velocity
    have rightOf : q*K<b.origin.1 := height ▸ east
    change EscapesWithReflectingTips ms b ∧ Escapes ms b
    rw [ray]
    exact eastward_cap_channel geo kPos qPos capHigh opens up fast b.origin.1 rightOf

theorem both_escape_of_eastward_departure {ms : Fin 4 → Mirror} {k q H K : ℝ} {r : Ray}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (capHigh : 0<H)
    (opens : k*k-1≤2*k*q)
    (left : 0≤sideValue (-k) r.origin) (right : 0<sideValue q r.origin)
    (up : 0<r.direction.2) (fast : q*r.direction.2<r.direction.1) :
    EscapesWithReflectingTips ms r ∧ Escapes ms r :=
  both_escape_from_closed_east_side geo kPos qPos capHigh opens left right.le up fast

/-- The earlier bounded-span case follows from the arbitrary-span continuation. -/
theorem both_escape_of_fast_eastward_departure {ms : Fin 4 → Mirror} {k q H K : ℝ} {r : Ray}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (capHigh : 0<H)
    (opens : k*k-1≤2*k*q) (_rightHigh : ∀ z∈(ms 1).closedSegment, 0≤z.2)
    (_nearWest : ∀ z∈(ms 2).closedSegment, z.1≤q*H)
    (left : 0≤sideValue (-k) r.origin) (right : 0<sideValue q r.origin)
    (up : 0<r.direction.2) (fast : q*r.direction.2<r.direction.1) :
    EscapesWithReflectingTips ms r ∧ Escapes ms r :=
  both_escape_of_eastward_departure geo kPos qPos capHigh opens left right up fast

private theorem affine_sign_near {u : ℝ} {f : ℝ → ℝ}
    (affine : ∀ v, f v=f 0+(f 1-f 0)*v) (pos : 0<f u) : HoldsNear u (fun v => 0<f v) := by
  rw [affine u] at pos
  exact (affine_positive pos).imp (fun v h => (affine v).symm ▸ h)

private theorem nearby_departures_on_side {ms : Fin 4 → Mirror} {k q h u : ℝ}
    {o : Point} {a : Ray} {prior : List (Fin 4)}
    (axis : h≠0) (kPos : 0<k) (qPos : 0<q) (leftLine : side (ms 0) (-k) 0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : CountedTipPrefix ms ⟨o,(h,u)⟩ (prior++[0]) a 0)
    (onLeft : sideValue (-k) a.origin=0) (below : a.origin.2≤0)
    (up : 0<a.direction.2) (fast : q*a.direction.2<a.direction.1) :
    ∃ σ : ℝ, (σ=0 ↔ a.origin.2<0) ∧ HoldsNear u (fun v =>
      (σ=0 ∨ 0<σ*(v-u)) → ∃ b, ClearPrefix ms ⟨o,(h,v)⟩ (prior++[0]) b ∧
      sideValue (-k) b.origin=0 ∧ b.origin.2<0 ∧ 0<b.direction.2 ∧ q*b.direction.2<b.direction.1) := by
  let F := frame ((prior++[0]).map ms)
  let vertex := F.point (0,0)
  let tilt := F.vector (-k,1)
  let numerator (v : ℝ) := h*(o.2-vertex.2)-v*(o.1-vertex.1)
  let denominator (v : ℝ) := h*tilt.2-v*tilt.1
  let velocity (v : ℝ) := F.unvector (h,v)
  have state_position {b : Ray} {v S : ℝ} (state : F.ray b=⟨advance o (h,v) S,(h,v)⟩)
      (onLine : sideValue (-k) b.origin=0) : numerator v=b.origin.2*denominator v := by
    have place : advance (0,0) (-k,1) b.origin.2=b.origin := by
      have line := sub_eq_zero.mp onLine
      apply Prod.ext
      · dsimp only [advance]
        linarith only [line]
      · simp [advance]
    have mapped : advance vertex tilt b.origin.2=advance o (h,v) S := by
      change advance (F.point (0,0)) (F.vector (-k,1)) b.origin.2=advance o (h,v) S
      rw [←map_advance,place]
      exact congrArg Ray.origin state
    have x := congrArg Prod.fst mapped
    have y := congrArg Prod.snd mapped
    dsimp only [advance] at x y
    dsimp only [numerator,denominator]
    nlinarith only [congrArg (fun z : ℝ => h*z) y,congrArg (fun z : ℝ => v*z) x]
  have state_velocity {b : Ray} {v S : ℝ} (state : F.ray b=⟨advance o (h,v) S,(h,v)⟩) :
      b.direction=velocity v := by
    have mapped : F.vector b.direction=(h,v) := congrArg Ray.direction state
    exact (unvector_vector F _).symm.trans (congrArg F.unvector mapped)
  obtain ⟨T,sample⟩ := exists_closed_checkpoint path.follows
  have nz : denominator u≠0 := by
    have transverse : a.direction.1*1≠a.direction.2*(-k) := by
      have east := (mul_pos qPos up).trans fast
      linarith only [east,mul_pos up kPos]
    have mapped := (map_transverse F a.direction ((-k,1):Point)).mpr transverse
    have dir : F.vector a.direction=(h,u) := congrArg Ray.direction sample.ray_eq
    rw [dir] at mapped
    exact sub_ne_zero.mpr mapped
  have sign : ∃ σ : ℝ, (σ=0 ↔ a.origin.2<0) ∧ HoldsNear u (fun v =>
      (σ=0 ∨ 0<σ*(v-u)) → 0< -denominator u*numerator v) := by
    rcases below.lt_or_eq with lower | apex
    · refine ⟨0,⟨fun _ => lower,fun _ => rfl⟩,?_⟩
      have numer := affine_sign_near (f := fun v => -denominator u*numerator v)
        (fun v => by dsimp only [numerator]; ring)
        (by
          rw [state_position sample.ray_eq onLeft]
          nlinarith only [mul_pos (neg_pos.mpr lower) (mul_self_pos.mpr nz)])
      exact numer.imp (fun _ h _ => h)
    · have origin : a.origin=(0,0) := by
        apply Prod.ext _ apex
        dsimp only [sideValue] at onLeft
        simpa [apex] using onLeft
      have mapped : F.point a.origin=advance o (h,u) T := congrArg Ray.origin sample.ray_eq
      rw [origin] at mapped
      have vertexX : vertex.1=o.1+T*h := congrArg (fun p : Point => p.1) mapped
      have time : 0<T := (sample.previous_hit 0 (by simp)).1
      have horizontal : o.1-vertex.1≠0 := by
        rw [vertexX,sub_add_cancel_left]
        exact neg_ne_zero.mpr (mul_ne_zero time.ne' axis)
      let σ := denominator u*(o.1-vertex.1)
      have slope : σ≠0 := mul_ne_zero nz horizontal
      have atZero : numerator u=0 := by rw [state_position sample.ray_eq onLeft,apex,zero_mul]
      refine ⟨σ,by simp [slope,apex],1,one_pos,fun v _ permit => ?_⟩
      have law : -denominator u*numerator v= -denominator u*numerator u+σ*(v-u) := by
        dsimp only [numerator,σ]
        ring
      rw [law,atZero,mul_zero,zero_add]
      exact permit.elim (fun zero => (slope zero).elim) id
  obtain ⟨σ,zero,numer⟩ := sign
  have denom := affine_sign_near (f := fun v => denominator u*denominator v)
    (fun v => by dsimp only [denominator]; ring) (mul_self_pos.mpr nz)
  have upNear := affine_sign_near (f := fun v => (velocity v).2)
    (fun v => by dsimp only [velocity,Frame.unvector,div_eq_mul_inv]; ring)
    (by rwa [←state_velocity sample.ray_eq])
  have fastNear := affine_sign_near (f := fun v => sideValue q (velocity v))
    (fun v => by dsimp only [sideValue,velocity,Frame.unvector,div_eq_mul_inv]; ring)
    (by rw [←state_velocity sample.ray_eq]; exact sub_pos.mpr fast)
  obtain ⟨signs,length,_,available⟩ := endpoint_constraints_for_prefix axis outside disjoint path
  have none : signs=[] := List.length_eq_zero_iff.mp length
  subst signs
  refine ⟨σ,zero,(((available.and (numer.and denom)).and upNear).and fastNear).imp ?_⟩
  rintro v ⟨⟨⟨route,num,denPos⟩,rise⟩,speed⟩ permit
  have numPos := num permit
  obtain ⟨b,prefixPath⟩ := route.1 (by simp)
  obtain ⟨S,state⟩ := exists_checkpoint prefixPath.follows
  obtain ⟨_,_,_,first,last⟩ := MirrorSlopePaths.split_last prefixPath.follows
  have onLine : sideValue (-k) b.origin=0 := by
    rw [last]
    exact at_point leftLine first.1
  have lower : b.origin.2<0 := by
    have law := state_position state.ray_eq onLine
    by_contra! nonneg
    nlinarith only [numPos,mul_nonneg nonneg denPos.le,
      congrArg (fun z : ℝ => denominator u*z) law]
  have dir := state_velocity state.ray_eq
  refine ⟨b,prefixPath,onLine,lower,dir.symm ▸ rise,?_⟩
  rw [dir]
  exact sub_pos.mp speed

/-- For a clear prefix ending below the apex on the left tilt, the last hit
stays below the apex and the departure inequalities persist on an open interval. -/
theorem nearby_departures_below_left {ms : Fin 4 → Mirror} {k q h u : ℝ}
    {o : Point} {a : Ray} {prior : List (Fin 4)}
    (axis : h≠0) (kPos : 0<k) (qPos : 0<q) (leftLine : side (ms 0) (-k) 0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : CountedTipPrefix ms ⟨o,(h,u)⟩ (prior++[0]) a 0)
    (onLeft : sideValue (-k) a.origin=0) (below : a.origin.2<0)
    (up : 0<a.direction.2) (fast : q*a.direction.2<a.direction.1) :
    HoldsNear u (fun v => ∃ b, ClearPrefix ms ⟨o,(h,v)⟩ (prior++[0]) b ∧
      sideValue (-k) b.origin=0 ∧ b.origin.2<0 ∧ 0<b.direction.2 ∧ q*b.direction.2<b.direction.1) := by
  obtain ⟨_,zero,near⟩ := nearby_departures_on_side axis kPos qPos leftLine outside disjoint
    path onLeft below.le up fast
  exact near.imp (fun _ valid => valid (.inl (zero.mpr below)))

/-- At the apex, one side of a sufficiently small launch interval moves the
last hit strictly below the apex and preserves the departure inequalities. -/
theorem apex_departures_below_left {ms : Fin 4 → Mirror} {k q h u : ℝ}
    {o : Point} {a : Ray} {prior : List (Fin 4)}
    (axis : h≠0) (kPos : 0<k) (qPos : 0<q) (leftLine : side (ms 0) (-k) 0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : CountedTipPrefix ms ⟨o,(h,u)⟩ (prior++[0]) a 0)
    (apex : a.origin=(0,0)) (up : 0<a.direction.2) (fast : q*a.direction.2<a.direction.1) :
    ∃ σ≠0, HoldsNear u (fun v => 0<σ*(v-u) → ∃ b,
      ClearPrefix ms ⟨o,(h,v)⟩ (prior++[0]) b ∧ sideValue (-k) b.origin=0 ∧
      b.origin.2<0 ∧ 0<b.direction.2 ∧ q*b.direction.2<b.direction.1) := by
  have onLeft : sideValue (-k) a.origin=0 := by simp [apex,sideValue]
  have height : a.origin.2=0 := congrArg (fun p : Point => p.2) apex
  obtain ⟨σ,zero,near⟩ := nearby_departures_on_side axis kPos qPos leftLine outside disjoint
    path onLeft height.le up fast
  exact ⟨σ,fun eq => (zero.mp eq).ne height,near.imp (fun _ valid positive => valid (.inr positive))⟩

#print axioms both_escape_of_fast_eastward_departure
#print axioms both_escape_of_eastward_departure
#print axioms nearby_departures_below_left
#print axioms apex_departures_below_left

end OMA.S_mo_286155.ObtuseUpperLeftDeparture
