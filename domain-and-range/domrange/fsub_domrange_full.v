(* F^DR_<: on FULL F<:, with pairs (paper, Sections 4-6).  This is the system
   of the paper's Figures 1-3: [s_all] may shrink the bound (contravariant
   bounds), so [t_tapp] needs no subtyping premise -- the argument's bound is
   lowered through [s_all] instead.  Apart from those two rules (and the proof
   cases and examples that use them) the file is identical to
   fsub_domrange_pair.v, whose quantifiers are kernel F<:.

   Main results: [stp_fundamental], [fundamental], and [safety].
   Axioms: functional and propositional extensionality.

   The correspondence with the paper is in ../README.md. *)

Require Import Coq.Lists.List.
Require Import Psatz.
Require Import Coq.Arith.Compare_dec.
Require Import Coq.Arith.Peano_dec.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.Bool.Bool.
Require Import FunctionalExtensionality.
Require Import PropExtensionality.

Import ListNotations.


(* =================== tactic ================ *)
Lemma beq_reflect : forall x y, reflect (x = y) (x =? y).
Proof.
  intros x y.
  apply iff_reflect. symmetry. apply Nat.eqb_eq.
Qed.


Lemma blt_reflect : forall x y, reflect (x < y) (x <? y).
Proof.
  intros x y.
  apply iff_reflect. symmetry. apply Nat.ltb_lt.
Qed.

Lemma ble_reflect : forall x y, reflect (x <= y) (x <=? y).
Proof.
  intros x y.
  apply iff_reflect. symmetry. apply Nat.leb_le.
Qed.
#[global] Hint Resolve blt_reflect ble_reflect beq_reflect : bdestruct.

Ltac bdestruct X :=
  let H := fresh in let e := fresh "e" in
                    evar (e: Prop);
                    assert (H: reflect e X); subst e;
                    [eauto with bdestruct
                    | destruct H as [H|H];
                      [ | try first [apply not_lt in H | apply not_le in H] ] ].

(* =================== env ================ *)
Fixpoint update {A} (σ : list A) (l : nat) (v : A) : list A :=
  match σ with
  | [] => σ
  | a :: σ' =>
      if (Nat.eqb l (length σ')) then (v :: σ') else (a :: (update σ' l v ))
  end.

Fixpoint insert {A} (σ : list A) (l : nat) (v : A) : list A :=
  match σ with
  | [] => σ
  | a :: σ' =>
      if (Nat.eqb l (length σ')) then (a :: v :: σ') else (a :: (insert σ' l v ))
  end.

(* Look up a free variable (deBruijn level) in env   *)
Fixpoint indexr {X : Type} (n : nat) (l : list X) : option X :=
  match l with
    | [] => None
    | a :: l' =>
      if (Nat.eqb n (length l')) then Some a else indexr n l'
  end.

Lemma indexr_head : forall {A} {x : A} {xs}, indexr (length xs) (x :: xs) = Some x.
  intros. simpl. destruct (Nat.eqb (length xs) (length xs)) eqn:Heq. auto.
  apply  Nat.eqb_neq  in Heq. contradiction.
Qed.

Lemma indexr_length : forall {A B} {xs : list A} {ys : list B}, length xs = length ys -> forall {x}, indexr x xs = None <-> indexr x ys = None.
Proof.
  intros A B xs.
  induction xs; intros; destruct ys; split; simpl in *; intros; eauto; try lia.
  - inversion H. destruct (PeanoNat.Nat.eqb x (length xs)). discriminate.
    specialize (IHxs _ H2 x). destruct IHxs. auto.
  - inversion H. rewrite <- H2 in H0. destruct (PeanoNat.Nat.eqb x (length xs)). discriminate.
    specialize (IHxs _ H2 x). destruct IHxs. auto.
Qed.

Lemma indexr_skip : forall {A} {x : A} {xs : list A} {i}, i <> length xs -> indexr i (x :: xs) = indexr i xs.
Proof.
  intros.
  rewrite <- PeanoNat.Nat.eqb_neq in H. auto.
  simpl. rewrite H. reflexivity.
Qed.

Lemma indexr_skips : forall {A} {xs' xs : list A} {i}, i < length xs -> indexr i (xs' ++ xs) = indexr i xs.
  induction xs'; intros; intuition.
  replace ((a :: xs') ++ xs) with (a :: (xs' ++ xs)).
  rewrite indexr_skip. eauto. rewrite app_length. lia. auto.
Qed.

Lemma indexr_var_some :  forall {A} {xs : list A} {i}, (exists x, indexr i xs = Some x) <-> i < length xs.
Proof.
  induction xs; intros; split; intros. inversion H. inversion H0.
  inversion H. inversion H. simpl in H0. destruct (PeanoNat.Nat.eqb i (length xs)) eqn:Heq.
  apply  Nat.eqb_eq  in Heq. rewrite Heq. auto. inversion H.
  simpl in H. rewrite Heq in H. apply IHxs in H. simpl. lia.
  simpl. destruct (PeanoNat.Nat.eqb i (length xs)) eqn:Heq.
  exists a. reflexivity. apply  Nat.eqb_neq  in Heq. simpl in H.
  apply IHxs. lia.
Qed.

(* easier to use for assumptions without existential quantifier *)
Lemma indexr_var_some' :  forall {A} {xs : list A} {i x}, indexr i xs = Some x -> i < length xs.
Proof.
  intros. apply indexr_var_some. exists x. auto.
Qed.

Lemma indexr_var_none :  forall {A} {xs : list A} {i}, indexr i xs = None <-> i >= length xs.
Proof.
  induction xs; intros; split; intros.
  simpl in *. lia. auto.
  simpl in H.
  destruct (PeanoNat.Nat.eqb i (length xs)) eqn:Heq.
  discriminate. apply IHxs in H. apply  Nat.eqb_neq  in Heq. simpl. lia.
  assert (Hleq: i >= length xs). {
    simpl in H. lia.
  }
  apply IHxs in Hleq. rewrite <- Hleq.
  apply indexr_skip. simpl in H. lia.
Qed.

Lemma indexr_insert_ge : forall {A} {xs xs' : list A} {x} {y}, x >= (length xs') -> indexr x (xs ++ xs') = indexr (S x) (xs ++ y :: xs').
  induction xs; intros.
  - repeat rewrite app_nil_l. pose (H' := H).
    rewrite <- indexr_var_none in H'.
    rewrite H'. symmetry. apply indexr_var_none. simpl. lia.
  - replace ((a :: xs) ++ xs') with (a :: (xs ++ xs')); auto.
    replace ((a :: xs) ++ y :: xs') with (a :: (xs ++ y :: xs')); auto.
    simpl. replace (length (xs ++ y :: xs')) with (S (length (xs ++ xs'))).
    destruct (Nat.eqb x (length (xs ++ xs'))) eqn:Heq; auto.
    repeat rewrite app_length. simpl. lia.
Qed.

Lemma indexr_insert_lt : forall {A} {xs xs' : list A} {x} {y}, x < (length xs') -> indexr x (xs ++ xs') = indexr x (xs ++ y :: xs').
  intros.
  rewrite indexr_skips; auto.
  erewrite indexr_skips.
  erewrite indexr_skip. auto.
  lia. simpl. lia.
Qed.

Lemma indexr_insert:  forall {A} {xs xs' : list A} {y}, indexr (length xs') (xs ++ y :: xs') = Some y.
  intros. induction xs.
  - replace ([] ++ y :: xs') with (y :: xs'); auto. apply indexr_head.
  - simpl. rewrite IHxs. rewrite app_length. simpl.
    destruct (PeanoNat.Nat.eqb (length xs') (length xs + S (length xs'))) eqn:Heq; auto.
    apply  Nat.eqb_eq  in Heq. lia.
Qed.

Lemma update_length : forall {A} {σ : list A} {l v}, length σ = length (update σ l v).
  induction σ; simpl; intuition.
  destruct (Nat.eqb l (length σ)) eqn:Heq; intuition.
  simpl. congruence.
Qed.

Lemma extends_length: forall {A} (H' H: list A), length H <= length (H' ++ H).
Proof.  intros. induction H'; simpl. auto. lia.
Qed.
#[global] Hint Resolve extends_length : core.

Lemma indexr_extend : forall  {A} (H' H: list A) x (v:A),
    indexr x H = Some v <-> indexr x (H'++H) = Some v /\ x < length H.
Proof.
    intros. split; intros; intuition; auto.
    apply indexr_var_some' in H0 as H0'.
    assert (Nat.eqb x (length H) = false) as E. eapply  Nat.eqb_neq; eauto. lia.
    rewrite indexr_skips; auto.
    apply indexr_var_some' in H0. auto.
    rewrite <- H1. rewrite indexr_skips; auto.
 Qed.

Lemma indexr_extend1: forall {A} (H: list A) x v (vx: A),
    indexr x H = Some v <-> indexr x (vx::H) = Some v /\ x < length H.
Proof.
    intros. split; intros.
    eapply indexr_extend with (H' := [vx]) in H0. intuition.
    erewrite indexr_extend with (H' := [vx]); eauto.
Qed.

Lemma update_indexr_miss : forall {A} {σ : list A} {l v l'}, l <> l' ->  indexr l' (update σ l v) = indexr l' σ.
  induction σ; simpl; intuition.
  destruct (Nat.eqb l (length σ)) eqn:Hls; destruct (Nat.eqb l' (length σ)) eqn:Hl's.
  apply  Nat.eqb_eq  in Hls. apply  Nat.eqb_eq  in Hl's. rewrite <- Hl's in Hls. contradiction.
  simpl. rewrite Hl's. auto.
  simpl. rewrite <- update_length. rewrite Hl's. auto.
  simpl. rewrite <- update_length. rewrite Hl's. apply IHσ. auto.
Qed.

Lemma update_indexr_hit : forall {A} {σ : list A} {l v}, l < length σ -> indexr l (update σ l v) = Some v.
  induction σ; simpl; intuition. lia.
  destruct (Nat.eqb l (length σ)) eqn:Hls.
  apply  Nat.eqb_eq  in Hls. rewrite Hls. apply indexr_head.
  simpl. rewrite <- update_length. rewrite Hls. apply  Nat.eqb_neq  in Hls.
  apply IHσ. lia.
Qed.

Lemma update_commute : forall {A} {σ : list A} {i j vi vj}, i <> j -> (update (update σ i vi) j vj) = (update (update σ j vj) i vi).
  induction σ; simpl; intuition.
  destruct (Nat.eqb i (length σ)) eqn:Heq.
  - assert (Heq' : Nat.eqb j (length σ) = false).
    apply  Nat.eqb_eq  in Heq. rewrite  Nat.eqb_neq . lia.
    rewrite Heq'. simpl. rewrite Heq'. rewrite <- update_length.
    rewrite Heq. auto.
  - destruct (Nat.eqb j (length σ)) eqn:Heq'; simpl.
    all: repeat rewrite <- update_length.
    all: rewrite Heq. all: rewrite Heq'. auto.
    rewrite IHσ; auto.
Qed.

Lemma update_inv : forall {A} {l : list A} {i v}, i > length l -> update l i v = l.
Proof.
  induction l; intros; simpl; auto.
  bdestruct (i =? length l). simpl in H. lia.
  bdestruct (i <? length l). simpl in H. lia.
  assert (length l < i) by lia. f_equal. apply IHl. auto.
Qed.

Lemma indexr_skips' : forall {A} {xs xs' : list A} {i}, i >= length xs -> indexr i (xs' ++ xs) = indexr (i - length xs) xs'.
  induction xs; intros; intuition.
  - rewrite app_nil_r. simpl. rewrite Nat.sub_0_r. auto.
  - simpl in *. destruct i; try lia.
    rewrite <- indexr_insert_ge; try lia.
    rewrite IHxs. simpl. auto. lia.
Qed.

Fixpoint delete_nth (n : nat) {A} (l : list A) : list A :=
  match l with
  | nil       => nil
  | cons x xs => if (Nat.eqb n (length xs)) then xs else x :: (delete_nth n xs)
  end.


(* =================================== *)

Module STLC.

(* ---------- language syntax ---------- *)

Definition id := nat.

Inductive ty : Type :=
  | TAny   : ty
  | TBot   : ty
  | TBool  : ty
  | TVar   : id -> ty
  | TFun   : ty -> ty -> ty
  | TAll   : ty -> ty -> ty
  | TDom   : ty -> ty
  | TRange : ty -> ty
  | TPair  : ty -> ty -> ty
  | TFst   : ty -> ty
  | TSnd   : ty -> ty
.

Inductive tm : Type :=
  | ttrue  : tm
  | tfalse : tm
  | tvar   : id -> tm
  | tapp   : tm -> tm -> tm
  | tabs   : tm -> tm
  | ttapp  : tm -> ty -> tm
  | ttabs  : tm -> tm
  | tpair  : tm -> tm -> tm
  | tfst   : tm -> tm
  | tsnd   : tm -> tm
.

Inductive vl: Type :=
  | vbool  :  bool -> vl
  | vabs   :  list vl -> tm -> vl
  | vtabs  :  list vl -> tm -> vl
  | vpair  :  vl -> vl -> vl
.

Definition venv := list vl.
Definition tenv := list (ty).
Definition kenv := list (ty).

#[global] Hint Unfold venv.
#[global] Hint Unfold tenv.
#[global] Hint Unfold kenv.


(* ---------- locally nameless ---------- *)

Fixpoint closed T n :=
  match T with
  | TAny => True
  | TBot => True
  | TBool => True
  | TVar x => x < n
  | TFun T3 T4 => closed T3 n /\ closed T4 n
  | TAll T3 T4 => closed T3 n /\ closed T4 (S n)
  | TDom T4 => closed T4 n
  | TRange T4 => closed T4 n
  | TPair T1 T2 => closed T1 n /\ closed T2 n
  | TFst T1 => closed T1 n
  | TSnd T2 => closed T2 n
  end.

Fixpoint splice n l (T : ty) {struct T} : ty :=
  match T with
  | TAny => TAny
  | TBot => TBot
  | TBool => TBool
  | TVar x => TVar (if x <? n then x else l+x)
  | TFun T3 T4 => TFun (splice n l T3) (splice n l T4)
  | TAll T3 T2   => TAll (splice n l T3) (splice n l T2)
  | TDom T2 => TDom (splice n l T2)
  | TRange T2 => TRange (splice n l T2)
  | TPair T1 T2 => TPair (splice n l T1) (splice n l T2)
  | TFst T1 => TFst (splice n l T1)
  | TSnd T2 => TSnd (splice n l T2)
  end.

Fixpoint subst T1 n T2 {struct T1} : ty :=
  match T1 with
  | TAny => TAny
  | TBot => TBot
  | TBool => TBool
  | TVar x => if x =? n then T2 else if x <? n then TVar x else TVar (x-1)
  | TFun T3 T4 => TFun (subst T3 n T2) (subst T4 n T2)
  | TAll T3 T4 => TAll (subst T3 n T2) (subst T4 n (splice n 1 T2))
  | TDom T4 => TDom (subst T4 n T2)
  | TRange T4 => TRange (subst T4 n T2)
  | TPair T3 T4 => TPair (subst T3 n T2) (subst T4 n T2)
  | TFst T3 => TFst (subst T3 n T2)
  | TSnd T4 => TSnd (subst T4 n T2)
  end.

Notation "‖ x ‖" := (length x) (at level 10). (* \Vert *)
Definition J_cons T J := map (splice (‖J‖) 1) (T :: J).
Notation "a :+: b" := (J_cons a b) (at level 10).

Notation "t ↑ n" := (splice n 1 t) (at level 10).
Notation "l ↑ᵐ n" := (map (splice n 1) l) (at level 10).

(* ---------- syntactic typing rules ---------- *)

Inductive stp : kenv -> ty -> ty -> Prop :=
| s_any: forall J T,
    stp J T TAny
| s_nothing: forall J T,
    stp J TBot T
| s_bool: forall J, (* covered by refl*)
    stp J TBool TBool
| s_fun: forall J T1 T2 T3 T4,
    stp J T3 T1 ->
    stp J T2 T4 ->
    stp J (TFun T1 T2) (TFun T3 T4)
| s_refl : forall J T,
    stp J T T
| s_trans: forall J T1 T2 T3,
    stp J T1 T2 ->
    stp J T2 T3 ->
    stp J T1 T3
| s_tvar : forall x J T,
    indexr x J = Some T ->
    stp J (TVar x) T
| s_all : forall J U1 U2 T1 T2,
    stp J U2 U1 ->
    stp (U2 :+: J) T1 T2 ->
    stp J (TAll U1 T1) (TAll U2 T2)
(* non-standard rules: *)
| s_dom_intro: forall J T1 T2,
    stp J T1 (TDom (TFun T1 T2))
| s_dom_elim: forall J T1 T2,
    stp J (TDom (TFun T1 T2)) T1
| s_range_elim: forall J T1 T2,
    stp J (TRange (TFun T1 T2)) T2
| s_range_intro: forall J T1 T2,
    stp J T2 (TRange (TFun T1 T2))
| s_dom_congr: forall J T1 T2,
    stp J T1 T2 ->
    stp J (TDom T2) (TDom T1)
| s_range_congr: forall J T1 T2,
    stp J T1 T2 ->
    stp J (TRange T1) (TRange T2)
(* pairs *)
| s_pair : forall J T1 T2 T3 T4,
    stp J T1 T3 ->
    stp J T2 T4 ->
    stp J (TPair T1 T2) (TPair T3 T4)
| s_fst_elim : forall J T1 T2,
    stp J (TFst (TPair T1 T2)) T1
| s_fst_intro : forall J T1 T2,
    stp J T1 (TFst (TPair T1 T2))
| s_snd_elim : forall J T1 T2,
    stp J (TSnd (TPair T1 T2)) T2
| s_snd_intro : forall J T1 T2,
    stp J T2 (TSnd (TPair T1 T2))
| s_fst_congr : forall J T1 T2,
    stp J T1 T2 ->
    stp J (TFst T1) (TFst T2)
| s_snd_congr : forall J T1 T2,
    stp J T1 T2 ->
    stp J (TSnd T1) (TSnd T2)
.

Inductive has_type : tenv -> kenv -> tm -> ty -> Prop :=
| t_true: forall env J,
    has_type env J ttrue TBool
| t_false: forall env J,
    has_type env J tfalse TBool
| t_var: forall x env J T,
    indexr x env = Some T ->
    has_type env J (tvar x) T
| t_app: forall env J f t T1 T2,
    has_type env J f (TFun T1 T2) ->
    has_type env J t T1 ->
    has_type env J (tapp f t) T2
| t_abs: forall env J t T1 T2,
    has_type (T1::env) J t T2 ->
    closed T1 (length J) ->
    has_type env J (tabs t) (TFun T1 T2)
| t_tapp: forall env J f (* t *) T1 T2,
    has_type env J f (TAll T1 T2) ->
    closed T1 (length J) ->
    (* stp J T1 U -> *)
    has_type env J (ttapp f T1) (subst T2 (length J) T1)
| t_tabs: forall env J t T1 T2,
    has_type (map (splice (length J) 1) env) (T1:+:J) t T2 ->
    closed T1 (length J) ->
    has_type env J (ttabs t) (TAll T1 T2)
| t_sub: forall env J t T1 T2,
    has_type env J t T1 ->
    stp J T1 T2 ->
    closed T2 (length J) ->
    has_type env J t T2
(* non-standard rules: *)
| t_app_dom_range: forall env J f t TF,
    has_type env J f TF ->
    has_type env J t (TDom TF) ->
    has_type env J (tapp f t) (TRange TF)
| t_stp_dom: forall env J t T1 T2,
    has_type env J t T1 ->
    closed T2 (length J) ->
    has_type env J t (TDom (TFun T1 T2))
| t_stp_range: forall env J t T1 T2,
    has_type env J t (TRange (TFun T1 T2)) ->
    has_type env J t T2
(* pairs *)
| t_pair : forall env J t1 t2 T1 T2,
    has_type env J t1 T1 ->
    has_type env J t2 T2 ->
    has_type env J (tpair t1 t2) (TPair T1 T2)
| t_fst_std : forall env J t T1 T2,
    has_type env J t (TPair T1 T2) ->
    has_type env J (tfst t) (T1)
| t_fst : forall env J t T T1 T2,
    has_type env J t T ->
    stp J T (TPair T1 T2) ->
    has_type env J (tfst t) (TFst T)
| t_snd_std : forall env J t T1 T2,
    has_type env J t (TPair T1 T2) ->
    has_type env J (tsnd t) (T2)
| t_snd : forall env J t T T1 T2,
    has_type env J t T ->
    stp J T (TPair T1 T2) ->
    has_type env J (tsnd t) (TSnd T)
.


(* ---------- operational semantics ---------- *)

Fixpoint teval(n: nat)(env: venv)(t: tm){struct n}: option (option vl) :=
  match n with
    | 0 => None
    | S n =>
      match t with
        | ttrue      => Some (Some (vbool true))
        | tfalse     => Some (Some (vbool false))
        | tvar x     => Some (indexr x env)
        | tabs y     => Some (Some (vabs env y))
        | ttabs y    => Some (Some (vtabs env y))
        | tapp ef ex   =>
          match teval n env ef with
            | None => None
            | Some None => Some None
            | Some (Some (vbool _)) => Some None
            | Some (Some (vtabs env2 ey)) => Some None
            | Some (Some (vpair _ _)) => Some None
            | Some (Some (vabs env2 ey)) =>
              match teval n env ex with
                | None => None
                | Some None => Some None
                | Some (Some vx) =>
                  teval n (vx::env2) ey
              end
          end
        | ttapp ef T1   =>
          match teval n env ef with
            | None => None
            | Some None => Some None
            | Some (Some (vbool _)) => Some None
            | Some (Some (vabs env2 ey)) => Some None
            | Some (Some (vpair _ _)) => Some None
            | Some (Some (vtabs env2 ey)) =>
                teval n env2 ey
          end
        | tpair t1 t2   =>
            match (teval n env t1) with
            | None => None
            | Some None => Some None
            | Some (Some v1) => match (teval n env t2) with
                | None => None
                | Some None => Some None
                | Some (Some v2) => Some (Some (vpair v1 v2))
                end
            end
        | tfst t =>
            match (teval n env t) with
            | None => None
            | Some None => Some None
            | Some (Some (vbool _)) => Some None
            | Some (Some (vabs env2 ey)) => Some None
            | Some (Some (vtabs env2 ey)) => Some None
            | Some (Some (vpair v1 v2)) => Some (Some v1)
            end
        | tsnd t =>
            match (teval n env t) with
            | None => None
            | Some None => Some None
            | Some (Some (vbool _)) => Some None
            | Some (Some (vabs env2 ey)) => Some None
            | Some (Some (vtabs env2 ey)) => Some None
            | Some (Some (vpair v1 v2)) => Some (Some v2)
            end
      end
  end.

Definition tevaln env e v := exists nm, forall n, n > nm -> teval n env e = Some (Some v).


(* ---------- LR definitions  ---------- *)

Inductive sel: Type :=
| sl_dom: sel
| sl_range: sel
| sl_fst : sel
| sl_snd : sel
.

Fixpoint pos s :=
  match s with
    | nil => true
    | sl_range :: i => pos i
    | sl_dom :: i => negb (pos i)
    | sl_fst :: i => pos i
    | sl_snd :: i => pos i
  end.


Definition vtype := vl -> list sel -> Prop.


Definition likeFunctionType (vt: vtype) :=
  forall i v,
    vt v i ->
    forall vx,
      vt vx (i++[sl_dom]) ->
      exists H' ty', v = vabs H' ty' /\
      exists vy,
        tevaln (vx::H') ty' vy /\
          vt vy (i++[sl_range]).

Definition likePair (vt: vtype) :=
  forall i v1 v2,
    vt (vpair v1 v2) i ->
      vt v1 (i ++ [sl_fst]) /\ vt v2 (i ++ [sl_snd])
.


Definition vstp : vtype -> vtype -> Prop :=
    fun vt1 vt2 => forall v s, if (pos s)
                        then (vt1 v s) -> (vt2 v s)
                        else (vt2 v s) -> (vt1 v s)
.

Lemma vstp_refl : forall VT,
  vstp VT VT.
Proof.
  simpl; intros. unfold vstp. intros; auto. destruct (pos s); intros; auto.
Qed.

Lemma vstp_trans : forall VT1 VT2 VT3,
  vstp VT1 VT2 -> vstp VT2 VT3 -> vstp VT1 VT3.
Proof.
  intros. unfold vstp in *; simpl in *. intros. specialize (H v s). specialize (H0 v s). destruct (pos s); auto.
Qed.



Definition vt_dom (vt1: vtype): vtype :=
  fun v i =>
    vt1 v (sl_dom::i).

Definition vt_range (vt1: vtype): vtype :=
  fun v i =>
    vt1 v (sl_range::i).




Fixpoint val_type (V: list vtype) T v i {struct T}: Prop :=
  match T, i, v with
  | TBool, nil, vbool b =>
      True
  | TVar x, i, v =>
      exists vt,
      indexr x V = Some vt /\ vt v i
  | TFun T1 T2, nil, vabs H ty =>
      forall vx,
        val_type V T1 vx nil ->
        exists vy,
          tevaln (vx::H) ty vy /\
          val_type V T2 vy nil
  | TAll T1 T2, nil, vtabs H ty =>
      forall vt,
        likeFunctionType vt ->
        likePair vt ->
        vstp vt (val_type V T1) ->
        exists vy,
          tevaln H ty vy /\
          val_type (vt::V) T2 vy nil
  | TPair T1 T2, nil, vpair v1 v2 =>
      val_type V T1 v1 nil /\
      val_type V T2 v2 nil
  | TDom TF, i, v =>
      val_type V TF v (sl_dom::i)
  | TRange TF, i, v =>
      val_type V TF v (sl_range::i)
  | TFst TP, i, v =>
      val_type V TP v (sl_fst::i)
  | TSnd TP, i, v =>
      val_type V TP v (sl_snd::i)
  | TFun T1 T2, sl_dom:: k, v =>
      val_type V T1 v k
  | TFun T1 T2, sl_range:: k, v =>
      val_type V T2 v k
  | TPair T1 T2, sl_fst:: k, v =>
      val_type V T1 v k
  | TPair T1 T2, sl_snd:: k, v =>
      val_type V T2 v k
  | TAny, i, v =>
      pos i = true
  | TBot, i, v =>
      pos i = false
  | TBool, nil, v =>
      False
  | TAll T1 T2, nil, v =>
      False
  | TBool, i, v =>
      pos i = true
  | TAll T1 T2, i, v =>
      pos i = true
  | _,_,_ =>
      False
  end.

Definition exp_type H V t T :=
  exists v,
    tevaln H t v /\
    val_type V T v nil.


Definition env_type (H: venv) (G: tenv) (V: list vtype) (J: kenv) :=
  length H = length G /\
  length V = length J /\
    (forall x T,
      indexr x G = Some T ->
      exists v,
        indexr x H = Some v /\
        val_type V T v nil) /\
    (forall x T,
      indexr x J = Some T ->
      exists vt,
        indexr x V = Some vt /\
        vstp (val_type V (TVar x)) (val_type V T) /\
        likeFunctionType vt /\
        likePair vt).


Definition sem_stp G (J: kenv) T1 T2 :=
  forall H V ,
    env_type H G V J ->
    vstp (val_type V T1) (val_type V T2)
.

Definition sem_type G J t T :=
  forall H V,
    env_type H G V J ->
    exp_type H V t T.


#[export] Hint Constructors ty: core.
#[export] Hint Constructors tm: core.
#[export] Hint Constructors vl: core.

#[export] Hint Constructors has_type: core.

#[export] Hint Constructors option: core.
#[export] Hint Constructors list: core.




(* ---------- helper lemmas: tsize, closed/splice/subst  ---------- *)

Lemma closedt_extend: forall T1 n n1,
    closed T1 n -> n <= n1 ->
    closed T1 n1.
                                           Proof.
  intros T1. induction T1; simpl in *; eauto.
  - lia.
  - intuition. eapply IHT1_1 in H1; eauto. eapply IHT1_2 in H2; eauto.
  - intuition. eapply IHT1_1 in H1; eauto. eapply IHT1_2 in H2; eauto. lia.
  - intuition. eapply IHT1_1 in H1; eauto. eapply IHT1_2 in H2; eauto.
Qed.

Lemma closedt_splice: forall T1 n l n1,
    closed T1 n1 ->
    closed (splice n l T1) (l+n1).
Proof.
  intros T1. induction T1; intros; simpl in *; eauto.
  - bdestruct (i <? n). simpl. lia. simpl. lia.
  - intuition.
  - replace (S (l+n1)) with (l+(S n1)). intuition. lia.
  - intuition.
Qed.

Lemma closedt_subst: forall T2 T1 n n1,
    closed T1 n ->
    closed T2 (S n) ->
    n1 <= n ->
    closed (subst T2 n1 T1) n.
Proof.
  intros T2.
  induction T2; intros; simpl in *; eauto.
  - bdestruct (i =? n1). eauto.
    bdestruct (i <? n1); intuition.
    simpl. lia. simpl. lia.
  - intuition.
  - intuition. eapply IHT2_2. eapply closedt_splice. eauto. eauto. lia.
  - intuition.
Qed.


Lemma splice_acc: forall e1 a b c,
  splice a c (splice a b e1) =
  splice a (c+b) e1.
Proof. induction e1; intros; simpl; intuition.
  + bdestruct (i <? a); intuition.
    bdestruct (i <? a); intuition.
    bdestruct (b+i <? a); intuition.
  + specialize (IHe1_1 a b c). specialize (IHe1_2 a b c).
    rewrite IHe1_1. rewrite IHe1_2. auto.
  + specialize (IHe1_1 a b c). specialize (IHe1_2 a b c).
    rewrite IHe1_1. rewrite IHe1_2. auto.
  + specialize (IHe1 a b c).
    rewrite IHe1. eauto.
  + specialize (IHe1 a b c).
    rewrite IHe1. eauto.
  + specialize (IHe1_1 a b c). specialize (IHe1_2 a b c).
    rewrite IHe1_1. rewrite IHe1_2. auto.
  + rewrite IHe1; eauto.
  + rewrite IHe1; eauto.
Qed.

Lemma splice_acc': forall e1 a b c,
  splice (b+a) c (splice a b e1) =
  splice a (c+b) e1.
Proof. induction e1; intros; simpl; intuition.
  + bdestruct (i <? a); intuition.
    bdestruct (i <? a); intuition.
    bdestruct (i <? b+a); intuition.
    bdestruct (b + i <? b + a); intuition.
  + specialize (IHe1_1 a b c). specialize (IHe1_2 a b c).
    rewrite IHe1_1. rewrite IHe1_2. auto.
  + specialize (IHe1_1 a b c). specialize (IHe1_2 a b c).
    rewrite IHe1_1. rewrite IHe1_2. auto.
  + specialize (IHe1 a b c).
    rewrite IHe1. auto.
  + specialize (IHe1 a b c).
    rewrite IHe1. auto.
  + specialize (IHe1_1 a b c). specialize (IHe1_2 a b c).
    rewrite IHe1_1. rewrite IHe1_2. auto.
  + rewrite IHe1; eauto.
  + rewrite IHe1; eauto.
Qed.

Lemma splice_zero: forall e1 a,
  (splice a 0 e1) = e1.
Proof. intros. induction e1; simpl; intuition.
  + bdestruct (i <? a); intuition.
  + rewrite IHe1_1. rewrite IHe1_2. auto.
  + rewrite IHe1_1. rewrite IHe1_2. auto.
  + rewrite IHe1. auto.
  + rewrite IHe1. auto.
  + rewrite IHe1_1. rewrite IHe1_2. auto.
  + rewrite IHe1; auto.
  + rewrite IHe1; auto.
Qed.


Lemma indexr_map: forall {A B} (M: list A) x v (f: A -> B),
    indexr x M = v ->
    indexr x (map f M) = (match v with Some v => Some (f v) | None => None end).
Proof.
  intros ? ? M. induction M; intros.
  simpl. destruct v; intuition. inversion H.
  simpl in *. rewrite map_length.
  bdestruct (x =? length M). subst v. congruence. eauto.
Qed.

Lemma indexr_map': forall {A B} (M: list A) x v (f: A -> B),
    indexr x (map f M) = Some v ->
    exists v', indexr x M = Some v' /\ v = f v'.
Proof.
  intros. erewrite indexr_map in H.
  2: { eapply indexr_var_some' in H. rewrite map_length in H.
       eapply indexr_var_some in H. destruct H. eauto. }
  remember (indexr x M). destruct o. inversion H.
  eexists. intuition. inversion H.
Qed.


(* ---------- helper lemmas: valt_weaken, subst, open  ---------- *)

Lemma valt_weaken': forall T V V1 vt,
    val_type (V1++V) T = val_type (V1++vt::V) (splice (length V) 1 T) .
Proof.
  intros T. induction T; intros.
  - simpl. auto.
  - simpl. auto.
  - simpl. auto.
  - simpl in *. apply functional_extensionality. intros v. apply functional_extensionality. intros s.  bdestruct (i <? length V); eauto.
    + erewrite <-indexr_insert_lt. eauto. eauto.
    + erewrite <-indexr_insert_ge. eauto. eauto.
  - simpl. apply functional_extensionality. intros v. apply functional_extensionality. intros k. destruct k; simpl in *. {
    destruct v; simpl in *; intros; eauto.
    specialize (IHT1 V V1 vt). rewrite IHT1. specialize (IHT2 V V1 vt). rewrite IHT2. auto. }
    destruct s. erewrite IHT1; eauto.
    destruct v; erewrite IHT2; eauto.
    auto. auto.
  - simpl in *; intros; eauto. specialize (IHT1 V V1 vt). rewrite IHT1.
    apply functional_extensionality. intros v. apply functional_extensionality. intros s. destruct s; auto. destruct v; auto.
    apply propositional_extensionality. split; intros. specialize (IHT2 V (vt0 :: V1) vt). simpl in IHT2. rewrite <- IHT2; auto.
      specialize (IHT2 V (vt0 :: V1) vt). simpl in IHT2. rewrite IHT2. auto.
  - simpl. erewrite IHT; eauto.
  - simpl. erewrite IHT; eauto.
  - simpl. apply functional_extensionality. intros v. apply functional_extensionality. intros k. destruct k; simpl in *. {
      destruct v; simpl in *; intros; eauto.
      specialize (IHT1 V V1 vt). rewrite IHT1. specialize (IHT2 V V1 vt). rewrite IHT2. auto. }
    destruct s; auto. erewrite IHT1; eauto. erewrite IHT2; eauto.
  - simpl. erewrite IHT; eauto.
  - simpl. erewrite IHT; eauto.
Qed.


Lemma valt_weaken: forall T V V1 vt v k,
    val_type (V1++V) T v k <-> val_type (V1++vt::V) (splice (length V) 1 T) v k.
Proof.
  intros. erewrite <- valt_weaken'; eauto. split; auto.
Qed.

Lemma valt_shrink: forall V vt v T k,
    val_type (vt::V) (splice (length V) 1 T) v k -> val_type V T v k.
Proof.
  intros. eapply valt_weaken with (V:=V) (V1:=@nil vtype). eauto.
Qed.

Lemma valt_extend: forall V vt v T k,
    val_type V T v k -> val_type (vt::V) (splice (length V) 1 T) v k.
Proof.
  intros. edestruct valt_weaken with (V:=V) (V1:=@nil vtype). eauto.
Qed.

Lemma valt_shrink_mult: forall V1 V v T k,
    val_type (V1++V) (splice (length V) (length V1) T) v k -> val_type V T v k.
Proof.
  intros V1. induction V1; intros. simpl in *. rewrite splice_zero in H. eauto.
  eapply IHV1. eapply valt_shrink. eauto.
  rewrite app_length. erewrite splice_acc'. eauto.
Qed.

Lemma valt_extend_mult: forall V1 V v T k,
    val_type V T v k -> val_type (V1++V) (splice (length V) (length V1) T) v k.
Proof.
  intros V1. induction V1; intros. simpl in *. rewrite splice_zero. eauto.
  eapply IHV1 in H. eapply valt_extend in H.
  rewrite app_length in H. erewrite splice_acc' in H. eauto.
Qed.

Lemma valt_extend_mult' : forall V1 V T,
    val_type V T = val_type (V1++V) (splice (length V) (length V1) T).
Proof.
  intros. apply functional_extensionality. intros. apply functional_extensionality. intros. apply propositional_extensionality.
  split. apply valt_extend_mult. apply valt_shrink_mult.
Qed.


Lemma valt_subst_gen': forall T2 T1 vt V V1,
    vt = (fun v k => val_type V T1 v k) ->
    val_type (V1 ++ vt :: V) T2 =
      val_type (V1++V) (subst T2 (length V) (splice (length V) (length V1) T1)).
Proof.
  intros T2. induction T2; intros.
  - simpl in *; split; eauto.
  - simpl in *; split; eauto.
  - simpl in *; split; eauto.
  - simpl in *. bdestruct (i =? length V); eauto; intros; eauto.
    + subst vt. apply functional_extensionality. intros v. apply functional_extensionality. intros s.
      apply propositional_extensionality. split; intros.
      * destruct H as [vt [? ?]]. eapply valt_extend_mult. subst i.
        rewrite indexr_skips in H. rewrite indexr_head in H. inversion H; subst. auto.
        simpl. auto.
      * exists (val_type (V1 ++ V) (splice (‖ V ‖) (‖ V1 ‖) T1)). split; auto.
        subst. rewrite indexr_skips. rewrite indexr_head. f_equal.
        rewrite <- valt_extend_mult'. auto. simpl; auto.
    + subst. apply functional_extensionality. intros v. apply functional_extensionality. intros s.
      bdestruct (i <? length V). simpl. erewrite <- indexr_insert_lt; auto.
      symmetry. simpl. erewrite indexr_insert_ge. replace (S (i - 1)) with i. auto. lia. lia.
  - apply functional_extensionality. intros v. apply functional_extensionality. intros k.
    destruct k. destruct v; simpl in *; intros; eauto.
    erewrite IHT2_1; eauto. erewrite IHT2_2; eauto.
    simpl. destruct s; simpl. erewrite IHT2_1; eauto. erewrite IHT2_2; eauto.
    auto. auto.
  - apply functional_extensionality. intros v. apply functional_extensionality. intros k.
    destruct k. destruct v; simpl in *; intros; eauto. erewrite <- IHT2_1; eauto.
    + apply propositional_extensionality. split; intros.
        specialize (IHT2_2 T1 vt V (vt0 :: V1) H). simpl in IHT2_2. specialize (H0 vt0 H1 H2 H3). destruct H0 as [vy [? ?]].
        exists vy. split; auto.
        rewrite splice_acc. replace (1 + ‖ V1 ‖) with (S (‖ V1 ‖)). simpl in *. replace (val_type (vt0 :: V1 ++ V) (subst T2_2 (‖ V ‖) (splice (‖ V ‖) (S (‖ V1 ‖)) T1))) with (val_type (vt0 :: V1 ++ vt :: V) T2_2). auto. lia.
        specialize (IHT2_2 T1 vt V (vt0 :: V1) H). simpl in IHT2_2. specialize (H0 vt0 H1 H2 H3). destruct H0 as [vy [? ?]]. auto.
        exists vy. split; auto.
        rewrite splice_acc in H4. replace (1 + ‖ V1 ‖) with (S (‖ V1 ‖)) in H3. simpl in *. replace (val_type (vt0 :: V1 ++ V) (subst T2_2 (‖ V ‖) (splice (‖ V ‖) (S (‖ V1 ‖)) T1))) with (val_type (vt0 :: V1 ++ vt :: V) T2_2) in H4. auto. lia.
    + simpl. auto.
  - simpl. erewrite IHT2; eauto.
  - simpl. erewrite IHT2; eauto.
  - simpl. apply functional_extensionality. intros v. apply functional_extensionality. intros k.
    destruct k. destruct v; simpl in *; intros; eauto.
    erewrite IHT2_1; eauto. erewrite IHT2_2; eauto.
    simpl. destruct s; simpl; auto. erewrite IHT2_1; eauto. erewrite IHT2_2; eauto.
  - simpl. erewrite IHT2; eauto.
  - simpl. erewrite IHT2; eauto.
Qed.

Lemma valt_subst_gen: forall T2 T1 v vt V V1 k,
    vt = (fun v k => val_type V T1 v k) ->
    val_type (V1 ++ vt :: V) T2 v k <->
      val_type (V1++V) (subst T2 (length V) (splice (length V) (length V1) T1)) v k.
Proof.
  intros. erewrite valt_subst_gen'; eauto. split; auto.
Qed.

Lemma valt_subst: forall V vt v T1 T2 k,
    vt = (fun v k => val_type V T1 v k) ->
    val_type (vt::V) T2 v k -> val_type V (subst T2 (length V) T1) v k.
Proof.
  intros.
  edestruct valt_subst_gen with (V:=V) (V1:=@nil vtype).
  eauto. simpl in *. eapply H1 in H0. rewrite splice_zero in H0.
  eauto.
Qed.

Lemma pos_app: forall i,
    pos (i++[sl_dom]) = negb (pos i).
Proof.
  intros i. induction i.
  - simpl. eauto.
  - simpl. destruct a. simpl.
    rewrite IHi. eauto. eauto. eauto. eauto.
Qed.

Lemma pos_app_fst: forall i,
    pos (i++[sl_fst]) = (pos i).
Proof.
  intros i. induction i.
  - simpl. eauto.
  - simpl. destruct a. simpl.
    rewrite IHi. eauto. eauto. eauto. eauto.
Qed.

Lemma pos_app_snd: forall i,
    pos (i++[sl_snd]) = (pos i).
Proof.
  intros i. induction i.
  - simpl. eauto.
  - simpl. destruct a. simpl.
    rewrite IHi. eauto. eauto. eauto. eauto.
Qed.

Lemma valt_functionally: forall T H G V J,
    env_type H G V J ->
    likeFunctionType (fun v i => val_type V T v i).
Proof.
  intros. induction T; simpl; intros ?????.
  - (* any *)
    rewrite pos_app in *. rewrite H1 in H2. inversion H2.
  - rewrite pos_app in *. rewrite H1 in H2. inversion H2.
  - (* bool *)
    destruct i; simpl in *. inversion H2.
    destruct s; rewrite pos_app, H1 in H2; inversion H2.
  - (* var *)
    destruct H1 as (?&?&?). destruct H2 as (?&?&?).
    assert (length V = length J). eapply H0.
    assert (i < length J). eapply indexr_var_some' in H1. lia.
    eapply indexr_var_some in H6. destruct H6 as (T & ?).
    eapply H0 in H6. destruct H6 as (vt & ? & HVs & IF & IP ).
    rewrite H6 in H2, H1. inversion H1. inversion H2. subst x x0.
    edestruct IF as (?&?&?&?&?&?). 2: eauto. eauto.
    eexists _,_. split. eauto. eexists. split. eauto. eexists. split. eauto. eauto.
  - (* fun *)
    destruct i. {destruct v; try contradiction.
    eexists _,_. split. eauto. eauto. }
    simpl in *. destruct s.
    eapply IHT1. eauto. eauto.
    eapply IHT2. eauto. eauto.
    inversion H1. inversion H1.
  - (* all *)
    destruct i; simpl in *. inversion H2.
    destruct s; rewrite pos_app, H1 in H2; inversion H2.
  - (* dom *)
    edestruct IHT as (?&?&?&?). eapply H1. eauto.
    eexists _,_. split. eauto. eauto.
  - (* range *)
    edestruct IHT as (?&?&?&?). eapply H1. eauto.
    eexists _,_. split. eauto. eauto.
  - destruct i. { destruct v; try contradiction. }
    simpl in *. destruct s; simpl in *. inversion H1. inversion H1.
    edestruct IHT1 as (?&?&?&?). eapply H1. eauto.
    eexists _, _. split. eauto. auto.
    edestruct IHT2 as (?&?&?&?). eapply H1. eauto.
    eexists _, _. split. eauto. auto.
  - edestruct IHT as (?&?&?&?). eapply H1. eauto.
    eexists _,_. split. eauto. eauto.
  - edestruct IHT as (?&?&?&?). eapply H1. eauto.
    eexists _,_. split. eauto. eauto.
Qed.


Lemma valt_pairly: forall T H G V J,
    env_type H G V J ->
    likePair (fun v i => val_type V T v i).
Proof.
  intros. induction T; simpl; intros; intros ????.
  - (* any *) rewrite pos_app_fst. rewrite pos_app_snd. auto.
  - rewrite pos_app_fst. rewrite pos_app_snd. auto.
  - (* bool *)
    destruct i; simpl in *. inversion H1.
    rewrite pos_app_snd. rewrite pos_app_fst. auto.
  - (* var *)
    destruct H0 as (?&?&?&?). destruct H1 as (vt&?&?).
    assert (length V = length J). eapply H2.
    assert (i < length J). eapply indexr_var_some' in H1. lia.
    eapply indexr_var_some in H7. destruct H7 as (T & ?).
    eapply H4 in H7. destruct H7 as (vt' & ? & HVs & IF & IP ).
    rewrite H7 in H1. inversion H1. subst vt'.
    edestruct IP as (?&?). eauto. split.
    eexists _. split. eauto. eauto. eexists _. split. eauto. eauto.
  - (* fun *)
    destruct i. inversion H1. destruct s.
    eapply IHT1. eauto. eauto.
    eapply IHT2. eauto. eauto.
    inversion H1.
  - (* all *)
    destruct i; simpl in *. inversion H1.
    rewrite pos_app_snd. rewrite pos_app_fst. auto.
  - (* dom *)
    edestruct IHT as (?&?). eapply H1. eauto.
  - (* range *)
    edestruct IHT as (?&?). eapply H1. eauto.
  - destruct i. simpl in *. auto.
    destruct s; try contradiction; simpl. eapply IHT1; eauto. eapply IHT2; eauto.
  - edestruct IHT as (?&?). eapply H1. eauto.
  - edestruct IHT as (?&?). eapply H1. eauto.
Qed.

(* ---------- LR helper lemmas  ---------- *)

Lemma envt_empty:
    env_type [] [] [] [].
Proof.
  intros. split. 2: split. 3: split.
  eauto. eauto. intros. inversion H. intros. inversion H.
Qed.

Lemma envt_extend: forall E G V J v1 T1,
    env_type E G V J ->
    val_type V T1 v1 nil ->
    env_type (v1::E) (T1::G) V J.
Proof.
  intros.
  remember H as WFE. clear HeqWFE.
  destruct H as (? & ? & ? & ?). split. 2: split. 3: split.
  simpl. eauto. simpl. eauto.
  intros x T IX. bdestruct (x =? length G).
  - subst x. rewrite indexr_head in IX. inversion IX. subst T1.
    exists v1. split. rewrite <- H. rewrite indexr_head. eauto.
    eauto.
  - rewrite indexr_skip in IX; eauto.
    eapply WFE in IX as IX. destruct IX as (v2 & ? & ?).
    exists v2. split. rewrite indexr_skip; eauto. lia.
    eauto.
  - eauto.
Qed.

Lemma envt_extend_tabs: forall E G V J vt1 T1,
    env_type E G V J ->
    likeFunctionType vt1 ->
    likePair vt1 ->
    vstp vt1 (val_type V T1) ->
    env_type E (map (splice (length V) 1) G) (vt1::V) (T1:+:J).
Proof.
  intros.
  remember H as WFE. clear HeqWFE.
  destruct H as (? & ? & ? & ?). split. 2: split. 3: split.
  rewrite map_length. eauto. simpl. eauto. rewrite map_length; auto.
  intros x T IX.
  eapply indexr_map' in IX. destruct IX as (T' & IX & ?).
  eapply WFE in IX as IX. destruct IX as (v2 & ? & ?).
  exists v2. split. eauto. subst T.
  eapply valt_extend in H8. eauto.
  intros. bdestruct (x =? length J).
  subst x. exists vt1. split. rewrite <-H3, indexr_head. split; eauto. split; auto.
  - unfold vstp; intros; simpl. rewrite H3. unfold J_cons in H6. rewrite map_cons in H6.
    erewrite <- map_length with (f := splice (‖J‖) 1) in H6 at 1. rewrite indexr_head in H6. inversion H6; subst.
    specialize (H2 v s). rewrite Nat.eqb_refl.
    destruct (pos s) eqn:Hq; intros. destruct H7 as [vt [? ?]].
    rewrite <- H3. apply valt_extend. inversion H7; subst. auto.
    exists vt1. split; auto. apply H2. rewrite <- H3 in H7. eapply valt_shrink; eauto.
  - unfold J_cons in H6. rewrite map_cons in H6. rewrite indexr_skip in H6; auto. rewrite indexr_skip. eapply indexr_map' in H6. destruct H6 as [T' [? ?]]. subst T.
    specialize (H5 x T' H6). destruct H5 as [vt [? [? ?]]]. exists vt. split; auto. split; auto.
    unfold vstp; simpl; intros. specialize (H8 v s).
    destruct (pos s) eqn:Hq; intros.
      destruct H10; auto. rewrite H3 in H10. rewrite <- Nat.eqb_neq in H7. rewrite H7 in H10. destruct H10.
      rewrite <- H3. apply valt_extend. apply H8. simpl. exists x0; split; auto.
    rewrite H3. rewrite <- Nat.eqb_neq in H7. rewrite H7. exists vt. split; auto. simpl in H8. rewrite <- H3 in H10. apply valt_shrink in H10. specialize (H8 H10).
    destruct H8 as [vt' [? ?]]. congruence.
    lia. rewrite map_length; auto.
Qed.



Lemma vstp_stp : forall J T1 T2 H G V,
  env_type H G V J ->
  stp J T1 T2 ->
  vstp (val_type V T1) (val_type V T2).
Proof.
  intros. generalize dependent V. generalize dependent G. induction H1; intros.
  - unfold vstp. intros. destruct (pos s) eqn:Hq; simpl. intros; auto. intros. rewrite Hq in H1. discriminate H1.
  - unfold vstp. intros. destruct (pos s) eqn:Hq; simpl. intros. rewrite Hq in H1. discriminate H1. intros. auto.
  - apply vstp_refl.
  - specialize (IHstp1 G V H0). specialize (IHstp2 G V H0). unfold vstp. intros.
    induction s; simpl.
    + destruct v; auto. intros. specialize (IHstp1 vx []). simpl in IHstp1. specialize (H1 vx (IHstp1 H2)). destruct H1 as [vy [? ?]]. exists vy. split; auto. specialize (IHstp2 vy []); auto.
    + destruct a; simpl. destruct (pos s) eqn:Hq. simpl. specialize (IHstp1 v s). rewrite Hq in IHstp1. auto.
      simpl. specialize (IHstp1 v s). rewrite Hq in IHstp1. auto.
      destruct (pos s) eqn:Hq. simpl. specialize (IHstp2 v s). rewrite Hq in IHstp2. auto.
      simpl. specialize (IHstp2 v s). rewrite Hq in IHstp2. auto.
      destruct (pos s); auto. destruct (pos s); auto.
  - apply vstp_refl.
  - eapply vstp_trans; eauto.
  - destruct H1 as [? [? [? ?]]]. specialize (H4 x T H0). destruct H4 as [vt [? [? ?]]]. auto.
  - unfold vstp. intros. simpl. destruct s.
    + simpl. destruct v; simpl; auto. intros. 
      assert (env_type H (G ↑ᵐ (‖ V ‖)) (vt :: V) (U2 :+: J)). { eapply envt_extend_tabs; eauto. } specialize (IHstp2 (G ↑ᵐ (‖ V ‖)) (vt :: V) H5).
      specialize (IHstp1 G V H0). assert (vstp vt (val_type V U1)). { eapply vstp_trans; eauto. } specialize (H1 vt H2 H3 H6). 
      destruct H1 as [vy [? ?]]. exists vy. split; auto. 
      unfold vstp in IHstp2. specialize (IHstp2 vy []); simpl in IHstp2. auto.
    + destruct (pos (s :: s0)); auto.
  - simpl. unfold vstp. intros. destruct (pos s); auto.
  - simpl. unfold vstp. intros. destruct (pos s); auto.
  - simpl. unfold vstp. intros. destruct (pos s); auto.
  - simpl. unfold vstp. intros. destruct (pos s); auto.
  - specialize (IHstp G V H0). unfold vstp in *. simpl; intros. specialize (IHstp v (sl_dom :: s)). simpl in *. destruct (pos s); auto.
  - specialize (IHstp G V H0). unfold vstp in *. simpl; intros. specialize (IHstp v (sl_range :: s)). simpl in *. auto.
  (* pairs *)
  - unfold vstp. intros. simpl. specialize (IHstp1 G V H0). specialize (IHstp2 G V H0). simpl in *. unfold vstp in *. destruct s.
    + simpl. destruct v; simpl; auto. intros. destruct H1.
      specialize (IHstp1 v1 []). specialize (IHstp2 v2 []). simpl in *. split; auto.
    + specialize (IHstp1 v (s0)). specialize (IHstp2 v s0). destruct s; simpl; auto. destruct (pos (s0)); simpl; auto. destruct (pos (s0)); simpl; auto.
  - simpl. unfold vstp. intros. destruct (pos s); auto.
  - simpl. unfold vstp. intros. destruct (pos s); auto.
  - simpl. unfold vstp. intros. destruct (pos s); auto.
  - simpl. unfold vstp. intros. destruct (pos s); auto.
  - specialize (IHstp G V H0). unfold vstp in *. simpl; intros. specialize (IHstp v (sl_fst :: s)). simpl in *. destruct (pos s); auto.
  - specialize (IHstp G V H0). unfold vstp in *. simpl; intros. specialize (IHstp v (sl_snd :: s)). simpl in *. auto.
Qed.

Theorem stp_fundamental: forall G J T1 T2,
    stp J T1 T2 ->
    sem_stp G J T1 T2.
Proof.
  intros. unfold sem_stp; intros. eapply vstp_stp; eauto.
Qed.


(* ---------- LR compatibility lemmas  ---------- *)

Lemma sem_true: forall G J,
    sem_type G J ttrue TBool.
Proof.
  intros. intros E V WFE.
  exists (vbool true). split.
  - exists 0. intros. destruct n. lia. simpl. eauto.
  - simpl. eauto.
Qed.

Lemma sem_false: forall G J,
    sem_type G J tfalse TBool.
Proof.
  intros. intros E V WFE.
  exists (vbool false). split.
  - exists 0. intros. destruct n. lia. simpl. eauto.
  - simpl. eauto.
Qed.

Lemma sem_var: forall G J x T,
    indexr x G = Some T ->
    sem_type G J (tvar x) T.
Proof.
  intros. intros E V WFE.
  eapply WFE in H as IX. destruct IX as (v & IX & VX).
  exists v. split.
  - exists 0. intros. destruct n. lia. simpl. rewrite IX. eauto.
  - eauto.
Qed.

Lemma sem_app_range: forall G J f t T1 T2,
    sem_type G J f (TFun T1 T2) ->
    sem_type G J t (TDom (TFun T1 T2)) ->
    sem_type G J (tapp f t) (TRange (TFun T1 T2)).
Proof.
  intros ? ? ? ? ? ? HF HX. intros E V WFE.
  destruct (HF E V WFE) as (vf & STF & VF).
  destruct (HX E V WFE) as (vx & STX & VX).
  destruct vf; simpl in VF; try contradiction.
  simpl in VX.
  edestruct (VF vx) as (vy & STY & VY). destruct vx; eapply VX.
  exists vy. split.
  - destruct STF as (n1 & STF).
    destruct STX as (n2 & STX).
    destruct STY as (n3 & STY).
    exists (1+n1+n2+n3). intros. destruct n. lia.
    simpl. rewrite STF, STX, STY. 2,3,4: lia.
    eauto.
  - simpl. destruct vy; eauto.
Qed.


Lemma sem_app_dom_range: forall G J f t TF,
    sem_type G J f TF ->
    sem_type G J t (TDom TF) ->
    sem_type G J (tapp f t) (TRange TF).
Proof.
  intros ? ? ? ? ? HF HX. intros E V WFE.
  destruct (HF E V WFE) as (vf & STF & VF).
  destruct (HX E V WFE) as (vx & STX & VX).

  simpl in VX.

  edestruct valt_functionally. eauto.
  eapply VF. eapply VX.

  destruct H as (?&?& vy & STY & VY). subst vf.

  exists vy. split.
  - destruct STF as (n1 & STF).
    destruct STX as (n2 & STX).
    destruct STY as (n3 & STY).
    exists (1+n1+n2+n3). intros. destruct n. lia.
    simpl. rewrite STF, STX, STY. 2,3,4: lia.
    eauto.
  - simpl. eapply VY.
Qed.

Lemma sem_stp_dom: forall G J t T1 T2,
    sem_type G J t T1 ->
    sem_type G J t (TDom (TFun T1 T2)).
Proof.
  intros ? ? ? ? ? HX. intros E V WFE.
  destruct (HX E V WFE) as (vx & STX & VX).
  exists vx. split. eauto. simpl. eauto.
Qed.

Lemma sem_stp_range: forall G J t T1 T2,
    sem_type G J t (TRange (TFun T1 T2)) ->
    sem_type G J t T2.
Proof.
  intros ? ? ? ? ? HX. intros E V WFE.
  destruct (HX E V WFE) as (vx & STX & VX).
  exists vx. split. eauto.
  destruct vx; eapply VX.
Qed.

(* ---------- LR subtyping compatibility lemmas  ---------- *)



Lemma sem_sub: forall G J t T1 T2,
    sem_type G J t T1 ->
    sem_stp G J T1 T2 ->
    sem_type G J t T2.
Proof.
  intros ? ? ? ? ? H1 ST12. intros E V WFE.
  destruct (H1 E V) as (vy & ? & VY). eauto.
  eexists. split. eauto. eapply (ST12 _ _ _ vy []). auto. Unshelve. eapply E. eapply WFE.
Qed.


Lemma sem_app: forall G J f t T1 T2,
    sem_type G J f (TFun T1 T2) ->
    sem_type G J t T1 ->
    sem_type G J (tapp f t) T2.
Proof.
  intros ? ? ? ? ? ? HF HX. intros E V WFE.
  destruct (HF E V WFE) as (vf & STF & VF).
  destruct (HX E V WFE) as (vx & STX & VX).
  destruct vf; simpl in VF; try contradiction.
  edestruct (VF vx) as (vy & STY & VY). eauto.
  exists vy. split.
  - destruct STF as (n1 & STF).
    destruct STX as (n2 & STX).
    destruct STY as (n3 & STY).
    exists (1+n1+n2+n3). intros. destruct n. lia.
    simpl. rewrite STF, STX, STY. 2,3,4: lia.
    eauto.
  - eauto.
Qed.

Lemma sem_abs: forall G J t T1 T2,
    sem_type (T1::G) J t T2 ->
    sem_type G J (tabs t) (TFun T1 T2).
Proof.
  intros ? ? ? ? ? HY. intros E V WFE.
  assert (length E = length G) as L. eapply WFE.
  assert (length V = length J) as LV. eapply WFE.
  exists (vabs E t). split.
  - exists 0. intros. destruct n. lia. simpl. eauto.
  - simpl. intros ? VX.
    edestruct HY as (? & ? & ?). eapply envt_extend; eauto.
    eexists. split. eauto. eauto.
Qed.

Lemma sem_tapp: forall G J f (* t *) T1 T2,
    sem_type G J f (TAll T1 T2) ->
    closed T1 (length J) ->
    (* stp J T1 U -> *)
    sem_type G J (ttapp f T1) (subst T2 (length J) T1).
Proof.
  intros ? ? ? ? ? HF CL1. intros E V WFE.
  assert (length E = length G) as L. eapply WFE.
  assert (length V = length J) as LV. eapply WFE.
  destruct (HF E V WFE) as (vf & STF & VF).
  destruct vf; simpl in VF; try contradiction.
  edestruct VF as (vy & STY & VY).
  eapply valt_functionally. eauto. eapply valt_pairly; eauto. eapply vstp_refl; eauto.
  exists vy. split.
  - destruct STF as (n1 & STF).
    destruct STY as (n3 & STY).
    exists (1+n1+n3). intros. destruct n. lia.
    simpl. rewrite STF, STY. 2,3: lia.
    eauto.
  - rewrite <- LV. eapply valt_subst. reflexivity. eauto.
Qed.


Lemma sem_tabs: forall G J t T1 T2,
    sem_type (map (splice (length J) 1) G) (T1:+:J) t T2 ->
    sem_type G J (ttabs t) (TAll T1 T2).
Proof.
  intros ? ? ? ? ? HY. intros E V WFE.
  assert (length E = length G) as L. eapply WFE.
  assert (length V = length J) as LV. eapply WFE.
  exists (vtabs E t). split.
  - exists 0. intros. destruct n. lia. simpl. eauto.
  - simpl. intros.
    destruct (HY E (vt::V)) as (? & ? & ?).
    rewrite <-LV. eapply envt_extend_tabs; eauto.
    eexists. split. eauto. eauto.
Qed.

Lemma sem_pair : forall G J t1 t2 T1 T2,
  sem_type G J t1 T1 ->
  sem_type G J t2 T2 ->
  sem_type G J (tpair t1 t2) (TPair T1 T2).
Proof.
  intros ? ? ? ? ? ? H1 H2. intros E V WFE.
  specialize (H1 E V WFE). specialize (H2 E V WFE).
  destruct H1 as [v1 [? ?]]. destruct H2 as [v2 [? ?]].
  unfold exp_type. exists (vpair v1 v2); split.
  - destruct H as (n1 & ST1).
    destruct H1 as (n3 & ST2).
    exists (1+n1+n3). intros. destruct n. lia.
    simpl. rewrite ST1. 2: lia.
    rewrite ST2; auto. lia.
  - simpl. split; auto.
Qed.

Lemma sem_fst_std : forall G J t T1 T2,
  sem_type G J t (TPair T1 T2) ->
  sem_type G J (tfst t) (T1).
Proof.
  intros. intros E V WFE.
  specialize (H E V WFE). destruct H as [v [? ?]].
  unfold exp_type. simpl in H0. destruct v; try contradiction.
  exists v1. split.
  - unfold tevaln in *. destruct H as [n].
    exists (n +1) . intros. destruct n0; try lia. specialize (H (n0)). simpl.
    rewrite H; auto. lia.
  - destruct H0; auto.
Qed.


Lemma sem_fst : forall G J t T T1 T2,
  stp J T (TPair T1 T2) ->
  sem_type G J t T ->
  sem_type G J (tfst t) (TFst T).
Proof.
  intros ? ? ? ? ? ? HS H. intros E V WFE.
  specialize (H E V WFE). destruct H as [v [? ?]]. eapply vstp_stp in HS. 2: eauto. specialize (HS v []); simpl in HS. specialize (HS H0). destruct v; try contradiction. destruct HS.
  unfold exp_type. simpl in H0.
  exists v1. split.
  - unfold tevaln in *. destruct H as [n].
    exists (n +1) . intros. destruct n0; try lia. specialize (H (n0)). simpl.
    rewrite H; auto. lia.
  - simpl. specialize (valt_pairly T _ _ _ _ WFE). intros. unfold likePair in H3. specialize (H3 [] _ _ H0); simpl in H3. destruct H3. auto.
Qed.

Lemma sem_snd_std : forall G J t T1 T2,
  sem_type G J t (TPair T1 T2) ->
  sem_type G J (tsnd t) (T2).
Proof.
  intros. intros E V WFE.
  specialize (H E V WFE). destruct H as [v [? ?]].
  unfold exp_type. simpl in H0. destruct v; try contradiction.
  exists v2. split.
  - unfold tevaln in *. destruct H as [n].
    exists (n +1) . intros. destruct n0; try lia. specialize (H (n0)). simpl.
    rewrite H; auto. lia.
  - destruct H0; auto.
Qed.

Lemma sem_snd : forall G J t T T1 T2,
  stp J T (TPair T1 T2) ->
  sem_type G J t T ->
  sem_type G J (tsnd t) (TSnd T).
Proof.
  intros ? ? ? ? ? ? HS H. intros E V WFE.
  specialize (H E V WFE). destruct H as [v [? ?]]. eapply vstp_stp in HS. 2: eauto. specialize (HS v []); simpl in HS. specialize (HS H0). destruct v; try contradiction. destruct HS.
  unfold exp_type. simpl in H0.
  exists v2. split.
  - unfold tevaln in *. destruct H as [n].
    exists (n +1) . intros. destruct n0; try lia. specialize (H (n0)). simpl.
    rewrite H; auto. lia.
  - simpl. specialize (valt_pairly T _ _ _ _ WFE). intros. unfold likePair in H3. specialize (H3 [] _ _ H0); simpl in H3. destruct H3. auto.
Qed.

(* ---------- LR fundamental property  ---------- *)

Theorem fundamental: forall G J t T,
    has_type G J t T ->
    sem_type G J t T.
Proof.
  intros ? ? ? ? W.
  induction W.
  - eapply sem_true; eauto.
  - eapply sem_false; eauto.
  - eapply sem_var; eauto.
  - eapply sem_app; eauto.
  - eapply sem_abs; eauto.
  - eapply sem_tapp; eauto.
  - eapply sem_tabs; eauto.
  - eapply sem_sub; eauto. eapply stp_fundamental; eauto.
  - eapply sem_app_dom_range; eauto.
  - eapply sem_stp_dom; eauto.
  - eapply sem_stp_range; eauto.
  - eapply sem_pair; eauto.
  - eapply sem_fst_std; eauto.
  - eapply sem_fst; eauto.
  - eapply sem_snd_std; eauto.
  - eapply sem_snd; eauto.
Qed.

Corollary safety: forall t T,
  has_type [] [] t T ->
  exp_type [] [] t T.
Proof.
  intros. eapply fundamental in H as ST; eauto.
  destruct (ST [] []) as (v & ? & ?).
  eapply envt_empty.
  exists v. intuition.
Qed.


(* ---------- other properties  ---------- *)


(* Note: the 'closed' predicate is not used in the proofs, but we find
   it still useful to guarantee that types are syntactically well-formed *)

Lemma hast_closed: forall G J t T,
    (forall x T1, indexr x G = Some T1 -> closed T1 (length J)) ->
    has_type G J t T ->
    closed T (length J).
Proof.
  intros. induction H0; simpl in *; eauto.
  - eapply IHhas_type1. eauto.
  - split. eauto. eapply IHhas_type. intros.
    bdestruct (x =? length env). inversion H2. subst. eauto.
    eapply H. eauto.
  - eapply closedt_subst. eauto. eapply IHhas_type. eauto. eauto.
  - split. eauto. rewrite map_length in IHhas_type. eapply IHhas_type. intros. eapply indexr_map' in H2.
    destruct H2 as (?&?&?). subst.
    eapply closedt_splice. eauto.
  - eapply IHhas_type. eauto.
  - specialize (IHhas_type H). destruct IHhas_type; auto.
  - specialize (IHhas_type H). destruct IHhas_type; auto.
Qed.



(* ---------- examples  ---------- *)

(* polymorphic id function: [T:*](x:T) -> T  *)

Definition polyId := ttabs (tabs (tvar 0)).

Definition polyIdType := TAll TBool (TFun (TVar 0) (TVar 0)).

Lemma polyIdHasType:
  has_type [] [] polyId polyIdType.
Proof.
  eapply t_tabs. eapply t_abs. eapply t_var.
  simpl. eauto. simpl. eauto. simpl. eauto.
Qed.

Lemma polyIdAppliedHasType:
  has_type [] [] (ttapp polyId TBool) (TFun TBool TBool).
Proof.
  replace (TFun TBool TBool) with (subst (TFun (TVar 0) (TVar 0)) 0 TBool).
  eapply t_tapp. eapply polyIdHasType. simpl. eauto. constructor.
Qed.


(* polymorphic eta expansion with dom and range: [F:*](f: F)(x: dom(F)) -> range(F)  *)

Definition idFun := tabs (tvar 0).

Definition etaFun := ttabs (tabs (tabs (tapp (tvar 0) (tvar 1)))).

Definition etaFunType' := TFun (TVar 0) (TFun (TDom (TVar 0)) (TRange (TVar 0))).

Definition etaFunType := TAll (TFun TBool TBool) etaFunType'.

Lemma etaHasType:
  has_type [] [] etaFun etaFunType.
Proof.
  eapply t_tabs. eapply t_abs. eapply t_abs.
  eapply t_app_dom_range. eapply t_var. simpl. eauto. eapply t_var. simpl. eauto.
  simpl. eauto. simpl. eauto. simpl. eauto.
Qed.

Lemma etaAppliedHasType:
  has_type [] [] (ttapp etaFun (TFun TBool TBool)) (subst etaFunType' 0 (TFun TBool TBool)).
Proof.
  eapply t_tapp. eapply etaHasType. simpl. eauto.
Qed.

Lemma etaWithArgHasType:
  has_type [] [] (tapp (tapp (ttapp etaFun (TFun TBool TBool)) idFun) ttrue) TBool.
Proof.
  eapply t_stp_range.
  eapply t_app. 2: { eapply t_stp_dom with (T2:=TBool). eapply t_true. simpl. eauto. }
  eapply t_app. 2: { eapply t_abs with (T1:=TBool). eapply t_var. simpl. eauto. simpl. eauto. }
  specialize etaAppliedHasType. intros. simpl in H. eauto.
Qed.


End STLC.
