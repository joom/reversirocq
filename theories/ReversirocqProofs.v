(** * The computer plays a best move

    The computer's search skips lines of play that cannot change its choice, and
    checks for a request to quit as it goes. Neither affects the move: unless the
    player quits, it is one that plain minimax, which looks at every line of
    play to the same depth, rates at least as high as any other. *)

From Stdlib Require Import List Arith Lia Bool Permutation ZArith.
Import ListNotations.
From ITree Require Import ITree.
From CraneSDL2 Require Import SDL.
From GameTrees Require Import Reversi.
From ReversirocqGame Require Import Reversirocq.
Import Reversirocq.
Local Open Scope nat_scope.

(** * The specification *)

(** The value of a position looking [depth] moves ahead at every line of play.
    Scores lie between 0 and 1000; black wants a high one and white a low one. *)
Fixpoint minimax (depth : nat) (g : Reversi.game) : nat :=
  match depth with
  | 0 => Reversi.heuristic_score g
  | S depth' =>
    match Reversi.get_result g with
    | Reversi.ongoing =>
      let values := map (minimax depth') (Reversi.executable_reversi_next g) in
      match Reversi.next_turn g with
      | Reversi.black => fold_right Nat.max 0 values
      | Reversi.white => fold_right Nat.min 1000 values
      end
    | _ => Reversi.heuristic_score g
    end
  end.

(** A successor of [g] that the player to move likes at least as much as any
    other. *)
Definition best_move (depth : nat) (g best : Reversi.game) : Prop :=
  In best (Reversi.executable_reversi_next g) /\
  forall other, In other (Reversi.executable_reversi_next g) ->
    Reversi.prefers (Reversi.next_turn g)
      (minimax depth other) (minimax depth best) = true.

(** An answer from SDL that does not ask the game to quit. *)
Definition no_quit {A : Type} (e : sdlE A) : A -> Prop :=
  match e in sdlE A return A -> Prop with
  | DrainEvents _ => fun events => events_request_quit events = false
  | _ => fun _ => True
  end.

(** [t] finishes with the result [r], whatever SDL answers, as long as no answer
    asks to quit. *)
Inductive yields {R : Type} (t : itree sdlE R) (r : R) : Prop :=
| YieldsRet : observe t = RetF r -> yields t r
| YieldsTau t' : observe t = TauF t' -> yields t' r -> yields t r
| YieldsVis A (e : sdlE A) k :
    observe t = VisF e k -> (forall a, no_quit e a -> yields (k a) r) ->
    yields t r.

(** * Running the effectful search *)

Lemma yields_observe {R} (t u : itree sdlE R) r :
  observe t = observe u -> yields u r -> yields t r.
Proof.
  intros E [H|t' H H'|A e k H H'].
  - apply YieldsRet; congruence.
  - apply (YieldsTau _ _ t'); [congruence | exact H'].
  - apply (YieldsVis _ _ A e k); [congruence | exact H'].
Qed.

Lemma yields_ret {R} (r : R) : yields (Ret r) r.
Proof. now apply YieldsRet. Qed.

Lemma observe_bind {A R} (t : itree sdlE A) (k : A -> itree sdlE R) :
  observe (ITree.bind t k) =
  match observe t with
  | RetF x => observe (k x)
  | TauF t' => TauF (ITree.bind t' k)
  | VisF e h => VisF e (fun a => ITree.bind (h a) k)
  end.
Proof. unfold observe at 1; cbn; now destruct (observe t). Qed.

Lemma yields_bind {A R} (t : itree sdlE A) (k : A -> itree sdlE R) x r :
  yields t x -> yields (k x) r -> yields (ITree.bind t k) r.
Proof.
  intros Ht Hk; induction Ht as [t x E|t x t' E _ IH|t x B e h E _ IH].
  - apply (yields_observe _ (k x)); [|exact Hk].
    now rewrite observe_bind, E.
  - apply (YieldsTau _ _ (ITree.bind t' k)); [|exact (IH Hk)].
    now rewrite observe_bind, E.
  - apply (YieldsVis _ _ B e (fun a => ITree.bind (h a) k));
      [|intros a Ha; exact (IH a Ha Hk)].
    now rewrite observe_bind, E.
Qed.

(** Draining events while nobody quits reports that nobody quit. *)
Lemma yields_drain : yields drain_thinking_events false.
Proof.
  apply (YieldsVis _ _ _ (DrainEvents sdl_keep_quit_and_escape)
           (fun events => ITree.bind (Ret events)
              (fun events => Ret (events_request_quit events)))); [reflexivity|].
  cbn; intros events H; apply YieldsRet; rewrite observe_bind; cbn; now rewrite H.
Qed.

(** The loops of the search over one position's successors, without events. *)
Fixpoint max_loop (f : nat -> nat -> Reversi.game * nat -> nat) (fuel : nat)
    (l : list (Reversi.game * nat)) (a b : nat) : nat :=
  match fuel, l with
  | S fuel', c :: rest =>
      let best := Nat.max a (f a b c) in
      if b <=? best then best else max_loop f fuel' rest best b
  | _, _ => a
  end.

Fixpoint min_loop (f : nat -> nat -> Reversi.game * nat -> nat) (fuel : nat)
    (l : list (Reversi.game * nat)) (a b : nat) : nat :=
  match fuel, l with
  | S fuel', c :: rest =>
      let best := Nat.min b (f a b c) in
      if best <=? a then best else min_loop f fuel' rest a best
  | _, _ => b
  end.

(** The search itself, without events. *)
Fixpoint search (depth width a b : nat) (g : Reversi.game) (known : nat) : nat :=
  match depth with
  | 0 => known
  | S depth' =>
    match Reversi.get_result g with
    | Reversi.ongoing =>
      let f a b c := search depth' width a b (fst c) (snd c) in
      match Reversi.next_turn g with
      | Reversi.black => max_loop f width (scored_reversi_next g) a b
      | Reversi.white => min_loop f width (scored_reversi_next g) a b
      end
    | _ => known
    end
  end.

(** Unless the player quits, the game's search computes exactly that. *)
Lemma yields_search width depth : forall a b g known,
  yields (responsive_eval_game depth width a b g known)
    (false, search depth width a b g known).
Proof.
  induction depth as [|depth IH]; intros a b g known;
    cbn [responsive_eval_game search]; [apply yields_ret|].
  destruct (Reversi.get_result g); try apply yields_ret.
  generalize (scored_reversi_next g) as l.
  destruct (Reversi.next_turn g); cbn zeta; intro l; revert l a b;
    generalize width at 2 4 as fuel;
    (induction fuel as [|fuel IHf]; intros [|[c s] l] a b; try apply yields_ret);
    cbn [max_loop min_loop];
    (eapply yields_bind; [apply yields_drain|]); cbn beta;
    (eapply yields_bind; [apply IH|]); cbn beta iota zeta; cbn [orb fst snd];
    match goal with |- context [if ?x <=? ?y then _ else _] => destruct (x <=? y) end;
    try apply yields_ret; apply IHf.
Qed.

(** * Pruning is harmless *)

(** [r] answers [v] as far as the window from [a] to [b] can tell: it is exact
    inside, and on the right side of the window outside. *)
Definition agrees (a b r v : nat) : Prop :=
  (a < v < b -> r = v) /\ (v <= a -> r <= a) /\ (b <= v -> b <= r).

Lemma max_loop_ge f b : forall n l a, a <= max_loop f n l a b.
Proof.
  induction n as [|n IH]; intros [|c l] a; cbn [max_loop]; try lia.
  destruct (b <=? _); [lia|]; specialize (IH l (Nat.max a (f a b c))); lia.
Qed.

Lemma min_loop_le f a : forall n l b, min_loop f n l a b <= b.
Proof.
  induction n as [|n IH]; intros [|c l] b; cbn [min_loop]; try lia.
  destruct (_ <=? a); [lia|]; specialize (IH l (Nat.min b (f a b c))); lia.
Qed.

Lemma max_loop_agrees f h b :
  (forall a c, a < b -> agrees a b (f a b c) (h c)) ->
  forall n l a, length l <= n -> a < b ->
  agrees a b (max_loop f n l a b) (Nat.max a (fold_right Nat.max 0 (map h l))).
Proof.
  intros H; induction n as [|n IH]; intros [|c l] a Hn Hab;
    cbn [max_loop map fold_right length] in *; try (unfold agrees; lia).
  pose proof (H a c Hab) as Hc.
  destruct (Nat.leb_spec b (Nat.max a (f a b c))) as [E|E].
  - unfold agrees in *; lia.
  - specialize (IH l (Nat.max a (f a b c)) ltac:(lia) E).
    pose proof (max_loop_ge f b n l (Nat.max a (f a b c))).
    set (R := max_loop _ _ _ _ _) in *; set (F := fold_right _ _ _) in *.
    unfold agrees in *; lia.
Qed.

Lemma min_loop_agrees f h a m :
  (forall b c, a < b -> b <= m -> agrees a b (f a b c) (h c)) ->
  forall n l b, length l <= n -> a < b -> b <= m ->
  agrees a b (min_loop f n l a b) (Nat.min b (fold_right Nat.min m (map h l))).
Proof.
  intros H; induction n as [|n IH]; intros [|c l] b Hn Hab Hb;
    cbn [min_loop map fold_right length] in *; try (unfold agrees; lia).
  pose proof (H b c Hab Hb) as Hc.
  destruct (Nat.leb_spec (Nat.min b (f a b c)) a) as [E|E].
  - unfold agrees in *; lia.
  - specialize (IH l (Nat.min b (f a b c)) ltac:(lia) E ltac:(lia)).
    pose proof (min_loop_le f a n l (Nat.min b (f a b c))).
    set (R := min_loop _ _ _ _ _) in *; set (F := fold_right _ _ _) in *.
    unfold agrees in *; lia.
Qed.

(** * Ordering the moves only reorders them *)

Lemma insert_permutation p x l :
  Permutation (insert_ordered_child p x l) (x :: l).
Proof.
  induction l as [|y l IH]; cbn; [easy|].
  destruct (ordered_child_goes_before p x y); [easy|].
  rewrite IH; apply perm_swap.
Qed.

Lemma scored_permutation g :
  Permutation (scored_reversi_next g)
    (map (fun c => (c, Reversi.heuristic_score c))
       (Reversi.executable_reversi_next g)).
Proof.
  unfold scored_reversi_next.
  induction (Reversi.executable_reversi_next g) as [|c l IH]; cbn; [easy|].
  rewrite insert_permutation; now constructor.
Qed.

Lemma strip_is_map l : strip_child_scores l = map fst l.
Proof. induction l as [|[c s] l IH]; cbn; congruence. Qed.

Lemma ordered_permutation g :
  Permutation (ordered_reversi_next g) (Reversi.executable_reversi_next g).
Proof.
  unfold ordered_reversi_next; rewrite strip_is_map, scored_permutation, map_map.
  cbn; now rewrite map_id.
Qed.

(** There are at most 64 moves, so a width of 64 leaves none out. *)
Lemma next_length g : length (Reversi.executable_reversi_next g) <= 64.
Proof.
  assert (H : length (Reversi.valid_positions (Reversi.current_board g)
                        (Reversi.next_turn g)) <= 64).
  { rewrite <- Reversi.all_positions_length; apply filter_length_le. }
  unfold Reversi.executable_reversi_next; revert H.
  generalize (Reversi.valid_positions (Reversi.current_board g) (Reversi.next_turn g)).
  intros l H; destruct (Reversi.get_result g); try apply Nat.le_0_l.
  destruct l; [apply le_n_S, Nat.le_0_l | now rewrite length_map].
Qed.

Lemma fold_permutation f (Hc : forall x y z : nat, f x (f y z) = f y (f x z)) m l l' :
  Permutation l l' -> fold_right f m l = fold_right f m l'.
Proof. induction 1; cbn; congruence. Qed.

Lemma max_swap x y z : Nat.max x (Nat.max y z) = Nat.max y (Nat.max x z).
Proof. lia. Qed.

Lemma min_swap x y z : Nat.min x (Nat.min y z) = Nat.min y (Nat.min x z).
Proof. lia. Qed.

(** * The search agrees with minimax *)

Lemma heuristic_le g : Reversi.heuristic_score g <= 1000.
Proof.
  unfold Reversi.heuristic_score, Reversi.clamp_score.
  destruct (Reversi.get_result g) as [[]| |]; lia.
Qed.

Lemma minimax_le depth : forall g, minimax depth g <= 1000.
Proof.
  induction depth as [|depth IH]; intro g; cbn [minimax]; [apply heuristic_le|].
  destruct (Reversi.get_result g); try apply heuristic_le.
  destruct (Reversi.next_turn g);
    induction (Reversi.executable_reversi_next g) as [|c l IHl];
    cbn [map fold_right]; try lia.
  specialize (IH c); lia.
Qed.

Theorem search_agrees width depth : 64 <= width -> forall a b g, a < b -> b <= 1000 ->
  agrees a b (search depth width a b g (Reversi.heuristic_score g)) (minimax depth g).
Proof.
  intro Hw; induction depth as [|depth IH]; intros a b g Hab Hb;
    cbn [search minimax]; [unfold agrees; lia|].
  destruct (Reversi.get_result g); try (unfold agrees; lia).
  pose proof (scored_permutation g) as P; pose proof (next_length g) as L.
  assert (Hl : length (scored_reversi_next g) <= width)
    by (rewrite (Permutation_length P), length_map; lia).
  set (f := fun a b (c : Reversi.game * nat) => search depth width a b (fst c) (snd c)).
  (* A child's score is trusted only where it is the heuristic one. *)
  set (f' := fun a b (c : Reversi.game * nat) =>
    search depth width a b (fst c) (Reversi.heuristic_score (fst c))).
  set (h := fun c : Reversi.game * nat => minimax depth (fst c)).
  assert (Hs : forall c, In c (scored_reversi_next g) ->
                 snd c = Reversi.heuristic_score (fst c)).
  { intros c Hc; apply (Permutation_in _ P), in_map_iff in Hc as [x [<- _]]; easy. }
  assert (Hm : Permutation (map h (scored_reversi_next g))
                 (map (minimax depth) (Reversi.executable_reversi_next g))).
  { rewrite P, map_map; reflexivity. }
  destruct (Reversi.next_turn g).
  - assert (E : forall n l a, (forall c, In c l -> snd c = Reversi.heuristic_score (fst c)) ->
      max_loop f n l a b = max_loop f' n l a b).
    { induction n as [|n IHn]; intros [|c l] a0 Hc; cbn [max_loop]; try easy.
      replace (f a0 b c) with (f' a0 b c)
        by (unfold f, f'; now rewrite (Hc c (or_introl eq_refl))).
      destruct (_ <=? _); [easy|]; apply IHn; intros; apply Hc; now right. }
    rewrite E by exact Hs.
    rewrite <- (fold_permutation _ max_swap 0 _ _ Hm).
    pose proof (max_loop_agrees f' h b (fun a c H => IH a b (fst c) H Hb)
      width _ a Hl Hab) as Q.
    set (R := max_loop _ _ _ _ _) in *; set (F := fold_right _ _ _) in *.
    unfold agrees in *; lia.
  - assert (E : forall n l b, (forall c, In c l -> snd c = Reversi.heuristic_score (fst c)) ->
      min_loop f n l a b = min_loop f' n l a b).
    { induction n as [|n IHn]; intros [|c l] b0 Hc; cbn [min_loop]; try easy.
      replace (f a b0 c) with (f' a b0 c)
        by (unfold f, f'; now rewrite (Hc c (or_introl eq_refl))).
      destruct (_ <=? _); [easy|]; apply IHn; intros; apply Hc; now right. }
    rewrite E by exact Hs.
    rewrite <- (fold_permutation _ min_swap 1000 _ _ Hm).
    pose proof (min_loop_agrees f' h a 1000 (fun b c H H' => IH a b (fst c) H H')
      width _ b Hl Hab Hb) as Q.
    set (R := min_loop _ _ _ _ _) in *; set (F := fold_right _ _ _) in *.
    unfold agrees in *; lia.
Qed.

Lemma search_le width depth : forall a b g, a <= b -> b <= 1000 ->
  search depth width a b g (Reversi.heuristic_score g) <= 1000.
Proof.
  induction depth as [|depth IH]; intros a b g Hab Hb; cbn [search]; [apply heuristic_le|].
  destruct (Reversi.get_result g); try apply heuristic_le.
  destruct (Reversi.next_turn g); [|eapply Nat.le_trans; [apply min_loop_le | exact Hb]].
  assert (Hs : forall c, In c (scored_reversi_next g) ->
                 snd c = Reversi.heuristic_score (fst c)).
  { intros c Hc; apply (Permutation_in _ (scored_permutation g)), in_map_iff in Hc
      as [x [<- _]]; easy. }
  revert a Hab Hs; generalize (scored_reversi_next g) as l, width at 2 as n.
  intros l n; revert l; induction n as [|n IHn]; intros [|c l] a Hab Hs;
    cbn [max_loop]; try lia.
  rewrite (Hs c (or_introl eq_refl)); pose proof (IH a b (fst c) Hab Hb) as U.
  destruct (Nat.leb_spec b (Nat.max a
    (search depth width a b (fst c) (Reversi.heuristic_score (fst c))))); [lia|].
  apply IHn; [lia|]; intros; apply Hs; now right.
Qed.

(** * Choosing the move *)

(** A rival that the player prefers gets its exact value; any other is turned
    down, as it would be with its exact value. *)
Lemma yields_rival width depth p best_score g :
  64 <= width -> best_score <= 1000 ->
  exists v, yields (responsive_rival_score depth width p best_score g) (false, v) /\
    Reversi.prefers p best_score v = Reversi.prefers p best_score (minimax depth g) /\
    (Reversi.prefers p best_score v = true -> v = minimax depth g).
Proof.
  intros Hw Hs; pose proof (minimax_le depth g) as M.
  destruct p; (eexists; split; [apply yields_search|]); cbn [Reversi.prefers].
  - pose proof (search_agrees width depth Hw (Nat.pred best_score) 1000 g
      ltac:(lia) ltac:(lia)) as P.
    pose proof (search_le width depth (Nat.pred best_score) 1000 g ltac:(lia) ltac:(lia)).
    set (R := search _ _ _ _ _ _) in *; unfold agrees in P.
    destruct (Nat.leb_spec best_score R), (Nat.leb_spec best_score (minimax depth g));
      split; intros; try discriminate; lia.
  - pose proof (search_agrees width depth Hw 0 (Nat.min 1000 (S best_score)) g
      ltac:(lia) ltac:(lia)) as P.
    pose proof (search_le width depth 0 (Nat.min 1000 (S best_score)) g ltac:(lia) ltac:(lia)).
    set (R := search _ _ _ _ _ _) in *; unfold agrees in P.
    destruct (Nat.leb_spec R best_score), (Nat.leb_spec (minimax depth g) best_score);
      split; intros; try discriminate; lia.
Qed.

Lemma prefers_refl p x : Reversi.prefers p x x = true.
Proof. destruct p; apply Nat.leb_refl. Qed.

Lemma prefers_trans p x y z :
  Reversi.prefers p x y = true -> Reversi.prefers p y z = true ->
  Reversi.prefers p x z = true.
Proof. destruct p; cbn; rewrite !Nat.leb_le; lia. Qed.

Lemma prefers_total p x y :
  Reversi.prefers p x y = false -> Reversi.prefers p y x = true.
Proof. destruct p; cbn; rewrite Nat.leb_gt, Nat.leb_le; lia. Qed.

Lemma yields_choose width depth p : 64 <= width -> forall rest first,
  exists best,
    yields (responsive_choose_best_game depth width p first (minimax depth first) rest)
      (false, best) /\
    In best (first :: rest) /\
    forall other, In other (first :: rest) ->
      Reversi.prefers p (minimax depth other) (minimax depth best) = true.
Proof.
  intro Hw; induction rest as [|g rest IH]; intro first.
  - exists first; split; [apply yields_ret|]; split; [now left|].
    intros other [<-|[]]; apply prefers_refl.
  - destruct (yields_rival width depth p _ g Hw (minimax_le depth first))
      as [v [Hy [Hp Hv]]].
    pose (next := if Reversi.prefers p (minimax depth first) v then g else first).
    destruct (IH next) as [best [Hb [Hin Hbest]]]; exists best; split; [|split].
    + cbn [responsive_choose_best_game].
      eapply yields_bind; [apply yields_drain|]; cbn beta.
      eapply yields_bind; [exact Hy|]; cbn beta iota zeta; cbn [orb].
      unfold next in Hb; destruct (Reversi.prefers p (minimax depth first) v) eqn:E;
        [rewrite Hv by reflexivity|]; exact Hb.
    + unfold next in Hin; destruct (Reversi.prefers p (minimax depth first) v);
        cbn in *; intuition.
    + assert (N : Reversi.prefers p (minimax depth first) (minimax depth next) = true /\
                  Reversi.prefers p (minimax depth g) (minimax depth next) = true).
      { unfold next; destruct (Reversi.prefers p (minimax depth first) v) eqn:E;
          rewrite Hp in E; split; auto using prefers_refl, prefers_total. }
      pose proof (Hbest next (or_introl eq_refl)) as B.
      intros other [<-|[<-|H]].
      * eapply prefers_trans; [apply N | exact B].
      * eapply prefers_trans; [apply N | exact B].
      * apply Hbest; now right.
Qed.

(** Unless the player quits, the computer's answer is a best move: no successor
    does better for it under minimax to the same depth. *)
Theorem ai_move_is_best width depth g :
  64 <= width -> Reversi.get_result g = Reversi.ongoing ->
  exists best,
    yields (responsive_ai_move depth width g) (false, Some best) /\
    best_move (Nat.pred depth) g best.
Proof.
  intros Hw Hg; unfold responsive_ai_move, best_move.
  pose proof (ordered_permutation g) as P; pose proof (next_length g) as L.
  rewrite firstn_all2 by (rewrite (Permutation_length P); lia).
  destruct (ordered_reversi_next g) as [|first rest] eqn:E.
  - exfalso; apply Permutation_nil in P; revert P.
    unfold Reversi.executable_reversi_next; rewrite Hg.
    destruct (Reversi.valid_positions _ _); discriminate.
  - destruct (yields_choose width (Nat.pred depth) (Reversi.next_turn g) Hw rest first)
      as [best [Hb [Hin Hbest]]].
    exists best; split; [|split].
    + eapply yields_bind; [apply yields_search|]; cbn beta iota zeta.
      assert (F : search (Nat.pred depth) width 0 1000 first
                    (Reversi.heuristic_score first) = minimax (Nat.pred depth) first).
      { pose proof (search_agrees width (Nat.pred depth) Hw 0 1000 first
          ltac:(lia) ltac:(lia)).
        pose proof (search_le width (Nat.pred depth) 0 1000 first ltac:(lia) ltac:(lia)).
        pose proof (minimax_le (Nat.pred depth) first); unfold agrees in *; lia. }
      rewrite F; eapply yields_bind; [exact Hb|]; apply yields_ret.
    + apply (Permutation_in _ P); exact Hin.
    + intros other Ho; apply Hbest, (Permutation_in _ (Permutation_sym P)), Ho.
Qed.

(** In particular at every level the game offers. *)
Corollary ai_plays_best_move d g :
  Reversi.get_result g = Reversi.ongoing ->
  exists best,
    yields (responsive_ai_move (difficulty_depth d) (difficulty_width d) g)
      (false, Some best) /\
    best_move (Nat.pred (difficulty_depth d)) g best.
Proof. now apply ai_move_is_best. Qed.
