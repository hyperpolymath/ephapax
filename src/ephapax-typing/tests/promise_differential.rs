// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
//
//! The Rust checker against the formal `let` / `let!` judgment.
//!
//! `verdicts.txt` holds every program of the test and what
//! `formal/PromiseCheck.v` says about it. `formal/experiments/promise/check.sh`
//! recomputes those verdicts from the proofs. This test makes sure that the
//! file holds exactly the programs listed here, runs the Rust checker on each,
//! and compares. `rust-disagreements.txt` lists the known differences. It has
//! to match exactly, so a new difference fails and so does a stale entry.
//!
//! After a wanted change, run with `UPDATE_DISAGREEMENTS=1` and review the diff.

use ephapax_syntax::{BaseTy, Expr, ExprKind as K, Literal, Span, Ty, UnaryOp};
use ephapax_typing::TypeChecker;
use std::collections::HashMap;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::rc::Rc;

/// Programs have at most this many nodes. The test of an `if` is not counted.
const SIZE: usize = 6;

#[derive(Clone, PartialEq, Eq, Hash)]
enum T {
    Num,
    Str,
    Unit,
    Pair(Rc<T>, Rc<T>),
    Sum(Rc<T>, Rc<T>),
    Fun(Rc<T>, Rc<T>),
}

impl T {
    fn linear(&self) -> bool {
        match self {
            T::Str => true,
            T::Pair(a, b) | T::Sum(a, b) => a.linear() || b.linear(),
            _ => false,
        }
    }
    /// A number or a string: the types put into pairs, sums and functions.
    fn small(&self) -> bool {
        matches!(self, T::Num | T::Str)
    }
    fn coq(&self) -> &'static str {
        if *self == T::Str {
            "str_t"
        } else {
            "num_t"
        }
    }
    fn rust(&self) -> Ty {
        if *self == T::Str {
            Ty::String("r".into())
        } else {
            Ty::Base(BaseTy::I32)
        }
    }
}

type R = Rc<E>;
/// Variables count binders outwards, as in the Rocq file.
enum E {
    Num,
    New,
    Var(usize),
    Let(R, R),
    LetB(R, R),
    Fn(T, R),
    App(R, R),
    Pair(R, R),
    Fst(R),
    Snd(R),
    Inl(T, R),
    Inr(T, R),
    Case(R, R, R),
    If(bool, R, R),
    Cat(R, R),
    Len(R),
    Succ(R),
    Drop(R),
    Copy(R),
}

type Programs = Rc<Vec<(R, T)>>;
type Memo = HashMap<(usize, Vec<T>), Programs>;

/// Every program of `n` nodes that is well typed when promises and use are
/// ignored.
fn programs(memo: &mut Memo, n: usize, ctx: &[T]) -> Programs {
    let key = (n, ctx.to_vec());
    if let Some(found) = memo.get(&key) {
        return found.clone();
    }
    let with = |t: &T| {
        let mut inner = ctx.to_vec();
        inner.push(t.clone());
        inner
    };
    let mut out: Vec<(R, T)> = Vec::new();
    let mut add = |e: E, t: T| out.push((Rc::new(e), t));
    if n == 1 {
        add(E::Num, T::Num);
        add(E::New, T::Str);
        for (i, t) in ctx.iter().rev().enumerate() {
            add(E::Var(i), t.clone());
        }
    }
    if n >= 2 {
        for (e, t) in programs(memo, n - 1, ctx).iter() {
            let e = || e.clone();
            match t {
                T::Pair(a, b) => {
                    add(E::Fst(e()), (**a).clone());
                    add(E::Snd(e()), (**b).clone());
                }
                T::Str => add(E::Len(e()), T::Num),
                T::Num => add(E::Succ(e()), T::Num),
                _ => {}
            }
            if t.linear() {
                add(E::Drop(e()), T::Unit);
            } else if *t == T::Num {
                add(E::Copy(e()), T::Pair(Rc::new(T::Num), Rc::new(T::Num)));
            }
            if t.small() {
                let (t, other) = (Rc::new(t.clone()), Rc::new(T::Num));
                add(E::Inl(T::Num, e()), T::Sum(t.clone(), other.clone()));
                add(E::Inr(T::Num, e()), T::Sum(other, t));
            }
        }
        for a in [T::Num, T::Str] {
            for (b, t) in programs(memo, n - 1, &with(&a)).iter() {
                if t.small() || *t == T::Unit {
                    add(
                        E::Fn(a.clone(), b.clone()),
                        T::Fun(Rc::new(a.clone()), Rc::new(t.clone())),
                    );
                }
            }
        }
        for k in 1..n - 1 {
            for (a, ta) in programs(memo, k, ctx).iter() {
                for (b, tb) in programs(memo, n - 1 - k, &with(ta)).iter() {
                    add(E::Let(a.clone(), b.clone()), tb.clone());
                    add(E::LetB(a.clone(), b.clone()), tb.clone());
                }
                for (b, tb) in programs(memo, n - 1 - k, ctx).iter() {
                    let both = || (a.clone(), b.clone());
                    if let T::Fun(arg, result) = ta {
                        if **arg == *tb {
                            add(E::App(both().0, both().1), (**result).clone());
                        }
                    }
                    if ta.small() && tb.small() {
                        let t = T::Pair(Rc::new(ta.clone()), Rc::new(tb.clone()));
                        add(E::Pair(both().0, both().1), t);
                    }
                    if *ta == T::Str && *tb == T::Str {
                        add(E::Cat(both().0, both().1), T::Str);
                    }
                    if ta == tb {
                        add(E::If(true, both().0, both().1), ta.clone());
                        add(E::If(false, both().0, both().1), ta.clone());
                    }
                }
                if let T::Sum(l, r) = ta {
                    for j in 1..n - 1 - k {
                        let right = programs(memo, n - 1 - k - j, &with(r));
                        for (x, tx) in programs(memo, j, &with(l)).iter() {
                            for (y, _) in right.iter().filter(|(_, ty)| ty == tx) {
                                add(E::Case(a.clone(), x.clone(), y.clone()), tx.clone());
                            }
                        }
                    }
                }
            }
        }
    }
    let out = Rc::new(out);
    memo.insert(key, out.clone());
    out
}

/// The closed programs that give a number or unit, smallest first.
fn corpus(size: usize) -> Vec<R> {
    let mut memo = Memo::new();
    let mut all = Vec::new();
    for n in 1..=size {
        let found = programs(&mut memo, n, &[]);
        all.extend(
            found
                .iter()
                .filter(|(_, t)| matches!(t, T::Num | T::Unit))
                .map(|(e, _)| e.clone()),
        );
    }
    all
}

/// The program as `formal/PromiseCheck.v` writes it.
fn coq(e: &E, out: &mut String) {
    let (name, parts): (String, Vec<&R>) = match e {
        E::Num => return out.push_str("(Num 1)"),
        E::New => return out.push_str("New"),
        E::Var(i) => return write!(out, "(Var {i})").unwrap(),
        E::Let(a, b) => ("Let".into(), vec![a, b]),
        E::LetB(a, b) => ("LetB".into(), vec![a, b]),
        E::Fn(t, b) => (format!("Fn {}", t.coq()), vec![b]),
        E::App(a, b) => ("App".into(), vec![a, b]),
        E::Pair(a, b) => ("Pair".into(), vec![a, b]),
        E::Fst(a) => ("Fst".into(), vec![a]),
        E::Snd(a) => ("Snd".into(), vec![a]),
        E::Inl(t, a) => (format!("Inl {}", t.coq()), vec![a]),
        E::Inr(t, a) => (format!("Inr {}", t.coq()), vec![a]),
        E::Case(a, b, c) => ("Case".into(), vec![a, b, c]),
        E::If(c, a, b) => (format!("If (Boo {c})"), vec![a, b]),
        E::Cat(a, b) => ("Cat".into(), vec![a, b]),
        E::Len(a) => ("Len".into(), vec![a]),
        E::Succ(a) => ("Succ".into(), vec![a]),
        E::Drop(a) => ("Drop".into(), vec![a]),
        E::Copy(a) => ("Copy".into(), vec![a]),
    };
    write!(out, "({name}").unwrap();
    for part in parts {
        out.push(' ');
        coq(part, out);
    }
    out.push(')');
}

/// The same program for the Rust checker. `depth` is the number of binders.
fn rust(depth: usize, e: &E) -> Expr {
    let name = |d: usize| format!("v{d}").into();
    let here = |e: &R| Box::new(rust(depth, e));
    let under = |e: &R| Box::new(rust(depth + 1, e));
    let kind = match e {
        E::Num => K::Lit(Literal::I32(1)),
        E::New => K::StringNew {
            region: "r".into(),
            value: "x".into(),
        },
        E::Var(i) => K::Var(name(depth - 1 - i)),
        E::Let(a, b) => K::Let {
            name: name(depth),
            ty: None,
            value: here(a),
            body: under(b),
        },
        E::LetB(a, b) => K::LetLin {
            name: name(depth),
            ty: None,
            value: here(a),
            body: under(b),
        },
        E::Fn(t, b) => K::Lambda {
            param: name(depth),
            param_ty: t.rust(),
            body: under(b),
        },
        E::App(f, a) => K::App {
            func: here(f),
            arg: here(a),
        },
        E::Pair(a, b) => K::Pair {
            left: here(a),
            right: here(b),
        },
        E::Fst(a) => K::Fst(here(a)),
        E::Snd(a) => K::Snd(here(a)),
        E::Inl(t, a) => K::Inl {
            ty: t.rust(),
            value: here(a),
        },
        E::Inr(t, a) => K::Inr {
            ty: t.rust(),
            value: here(a),
        },
        E::Case(s, a, b) => K::Case {
            scrutinee: here(s),
            left_var: name(depth),
            left_body: under(a),
            right_var: name(depth),
            right_body: under(b),
        },
        E::If(c, a, b) => K::If {
            cond: Box::new(Expr::new(K::Lit(Literal::Bool(*c)), Span::dummy())),
            then_branch: here(a),
            else_branch: here(b),
        },
        E::Cat(a, b) => K::StringConcat {
            left: here(a),
            right: here(b),
        },
        E::Len(a) => K::StringLen(here(a)),
        E::Succ(a) => K::UnaryOp {
            op: UnaryOp::Neg,
            operand: here(a),
        },
        E::Drop(a) => K::Drop(here(a)),
        E::Copy(a) => K::Copy(here(a)),
    };
    Expr::new(kind, Span::dummy())
}

fn accepted(e: &E) -> bool {
    let program = K::Region {
        name: "r".into(),
        body: Box::new(rust(0, e)),
    };
    TypeChecker::new()
        .check(&Expr::new(program, Span::dummy()))
        .is_ok()
}

fn root(path: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

/// The programs alone, one on each line. `verdicts.sh` reads this.
#[test]
#[ignore = "writes the file named by PROGRAMS, for verdicts.sh"]
fn write_programs() {
    let size = std::env::var("SIZE").map_or(SIZE, |s| s.parse().expect("SIZE is a number"));
    let mut out = String::new();
    for e in corpus(size) {
        coq(&e, &mut out);
        out.push('\n');
    }
    std::fs::write(
        std::env::var("PROGRAMS").expect("PROGRAMS names a file"),
        out,
    )
    .unwrap();
}

/// Compares the checker with a verdict file. Gives the differences and the
/// number of programs that both sides accept.
fn compare(size: usize, verdicts: &str) -> (String, usize) {
    let corpus = corpus(size);
    let lines: Vec<&str> = verdicts.lines().collect();
    assert_eq!(
        lines.len(),
        corpus.len(),
        "the verdict file is out of date: see its README"
    );
    let (mut differences, mut both) = (String::new(), 0);
    for (e, line) in corpus.iter().zip(lines) {
        let (verdict, program) = line.split_once(' ').expect("a verdict and a program");
        let mut text = String::new();
        coq(e, &mut text);
        assert_eq!(
            program, text,
            "the verdict file is out of date: see its README"
        );
        let kind = match (accepted(e), verdict) {
            (true, "Typed") => {
                both += 1;
                continue;
            }
            (false, "Loses" | "Refused") => continue,
            (true, "Loses") => "rust-accepts-a-loss",
            (true, "Refused") => "rust-accepts-formal-refuses",
            (false, "Typed") => "rust-rejects-formal-accepts",
            _ => panic!("unknown verdict {verdict}"),
        };
        writeln!(differences, "{kind} {program}").unwrap();
    }
    (differences, both)
}

#[test]
fn the_rust_checker_differs_from_the_judgment_only_where_listed() {
    let verdicts =
        std::fs::read_to_string(root("formal/experiments/promise/verdicts.txt")).unwrap();
    let (now, both) = compare(SIZE, &verdicts);
    // A checker that rejects everything, or verdicts that do, must not pass.
    assert!(
        both > 1000,
        "only {both} programs are accepted by both sides"
    );
    for wanted in ["Typed ", "Loses ", "Refused "] {
        assert!(
            verdicts.lines().any(|l| l.starts_with(wanted)),
            "no {wanted}verdict"
        );
    }

    let path = root("src/ephapax-typing/tests/rust-disagreements.txt");
    if std::env::var_os("UPDATE_DISAGREEMENTS").is_some() {
        std::fs::write(&path, &now).unwrap();
        return;
    }
    let listed = std::fs::read_to_string(&path).unwrap();
    if now == listed {
        return;
    }
    let only = |a: &str, b: &str| {
        let b: std::collections::HashSet<&str> = b.lines().collect();
        a.lines()
            .filter(|l| !b.contains(l))
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    let (new, gone) = (only(&now, &listed), only(&listed, &now));
    let show = |v: &[String]| {
        v.iter()
            .take(10)
            .map(|l| format!("  {l}\n"))
            .collect::<String>()
    };
    panic!(
        "The Rust checker and the formal judgment have drifted.\n\
         {} new differences, for example:\n{}{} listed differences are gone, for example:\n{}\
         If this is what you wanted, run again with UPDATE_DISAGREEMENTS=1 and review the diff.",
        new.len(),
        show(&new),
        gone.len(),
        show(&gone)
    );
}

/// The same comparison on a larger file, made with `SIZE` and `verdicts.sh`.
#[test]
#[ignore = "reads the file named by VERDICTS"]
fn summary_of_a_larger_run() {
    let size = std::env::var("SIZE")
        .expect("SIZE")
        .parse()
        .expect("SIZE is a number");
    let verdicts = std::fs::read_to_string(std::env::var("VERDICTS").expect("VERDICTS")).unwrap();
    let (differences, both) = compare(size, &verdicts);
    let count = |k: &str| differences.lines().filter(|l| l.starts_with(k)).count();
    println!(
        "programs: {}, accepted by both: {both}",
        verdicts.lines().count()
    );
    for kind in [
        "rust-accepts-a-loss",
        "rust-accepts-formal-refuses",
        "rust-rejects-formal-accepts",
    ] {
        println!("{kind}: {}", count(kind));
    }
}
