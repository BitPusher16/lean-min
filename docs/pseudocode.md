# Pseudocode

There are 4 stages, 5 rewrites on a term, and 9 rewrites on a proof. Taken together, they are the whole path from a syntax tree to a conclusion.

The stages are `parse`, `names`, `compute`, and `prove`. Parse builds the tree. Names checks the binders and records the declaration type. Compute and prove are the two places an expression changes.

A term rewrite is one of `compute_zeta`, `compute_beta`, `compute_eta`, `compute_unfold`, or `compute_case`. `normalize` applies only those five, innermost first, until none applies. A sequence longer than 10000 steps stops.

A proof rewrite turns a proof into the proposition it proves. There are nine: `name`, `apply`, `function`, `let`, `refl`, `sym`, `trans`, `cong`, and `match`. When the goal is already known, `function` and `let` use a second form, `rule_function_checked` and `rule_let_checked`. `rule_let_checked` replaces the bound name in the proof body and then checks that body. Bare `REFL` is handled by `rule_refl_goal`, which builds `REFL` of the goal's left side, runs `rule_refl`, and accepts with `same`. The logged step is `rule_refl`.

`rule_sort`, `rule_arrow`, and `rule_equation` only answer a sort question. They never record a step. `sort_of` asks that question with tracing off, so the `name` and `apply` steps inside the question are not recorded either. Counting methods gives fifteen names: the nine rewrites, the two checked forms, `rule_refl_goal`, and the three sort rules. The nine are the proof rewrites.

Before a `match` case is checked, two substitutions run. `assume_smaller` builds the type of each `WITH` name from a copy of the goal, with the scrutinee replaced by one smaller field, and binds that name. `open_case` rewrites the goal the case is checked against, replacing the scrutinee by the constructor applied to the field names. A log line for either one is kept only when the text changes.

`same` is alpha-equivalence. Where a proof is read by inference, `same` accepts it when the proposition it gives and the goal are alpha-equivalent. The checked forms accept by checking their pieces against the goal. The normalized goal is the conclusion. Names stores the declaration type. The names stage logs `proved`, and the file result records that the theorem passed.

A file is parsed once into a list of declarations. Each declaration then runs one of the three algorithms below. A data declaration or a definition that is rejected stops the file. A theorem that is rejected is reported, later declarations still run, and that theorem is not stored.

## Add a data

A data declaration is a name and its constructors, closed by `END`. It runs names only.

```text
add_data(declaration):
  names:
    record the type name at sort TYPE
    for each constructor:
      each field names a data type already recorded
      the field is strictly positive in this type
      the constructor's type is one arrow per field, ending at this type
      record the constructor at that type
    one constructor has no field of this type
```

Recording a name calls `normalize` on its type, with nothing logged. A data declaration has no redex, so no rewrite step fires. The type and its constructors are then available to later declarations.

## Add a definition

A definition is a name, its parameters, a stated type, and a body.

```text
add_def(declaration):
  parse:
    the stated type and the body are the trees already built

  names:
    for each parameter, in order:
      sort_of infers its type and requires the result to be a sort
      compute normalizes that type with the five term rewrites
      bind the parameter at the normalized type
    sort_of does the same for the stated type
    the declaration type wraps the stated type in one arrow per parameter,
    using the parameter types as written

  if the body is a match on one parameter,
  and no other parameter's type mentions that parameter,
  and no case contains another match:
    prove:
      check_match(body, stated type), with tracing off
      so this match step is not logged
      each case still calls prove on its body
      that inner prove traces when the case goal is a proposition
    compute does not rewrite this body
    compute_case rewrites a call later, once that call is fully applied
    and the matched argument is a constructor

  otherwise:
    a match under a function is rejected
    a match under a let is checked inside that let,
    and a case there is traced when its goal is a proposition
    the top-level check of the body runs with tracing off
    compute normalizes the body with the five term rewrites
    that normal form is reported

  names:
    store the name at the declaration type
    store the parameters and the body as written,
    for compute_unfold and compute_case
```

The body stored for later rewrites is the body as written. The normal form is the report from compute, not a replacement of that body. `sort_of` infers a type with whichever rule fits it. A name such as `Bool` is `name`. An arrow is `arrow`. An equation is `equation`.

## Evaluate a theorem

A theorem is a name, its parameters, a stated type, and a proof. The stated type is the goal.

```text
evaluate_theorem(declaration):
  parse:
    the goal and the proof are the trees already built

  names:
    the same parameter and stated-type work as add_def
    the sort of the stated type is PROP

  prove(proof, goal):
    the goal is a proposition, so tracing is on
    compute normalizes the goal with the five term rewrites
    read the proof, one node at a time:
      function, when the goal is an arrow: rule_function_checked
        the domain must be alpha-equivalent to the goal's domain
        the body is checked against the goal's result
      let, when the goal is known: rule_let_checked
        the value is checked against its type
        the name is replaced by that value in the body
        the rewritten body is checked against the same goal
      bare REFL: rule_refl_goal
        the goal must be an equation
        rule_refl proves the left side equal to itself
        same requires the goal to be that equation
      refl(term), sym, trans, cong, name, apply, and function
        when the goal is not an arrow:
        the proof rewrite for that node
        same accepts it when the proposition it gives
        and the goal are alpha-equivalent
      match:
        check_match(proof, goal)
        match then gives the original goal
      sort, arrow, and equation answer a sort question
        and record nothing
    a proof rewrite is kept when its result is a proposition
    that result is normalized by the five term rewrites
    the normalized goal is the conclusion

  names:
    store the declaration type
    log proved
    the file result records that this theorem passed
```

```text
check_match(proof, goal):
  the scrutinee is a local name whose type is a data type
  the scrutinee is not in scope inside a case
  the cases are exactly the constructors of that type
  a local whose type mentions the scrutinee is hidden
  the goal may not mention a hidden name
  for each case:
    the field names match the constructor
    assume_smaller builds each WITH name's type and binds it
    open_case rewrites the goal into the case goal
    prove the case body against that case goal
```

Every node the parser can build is one of those readings, and every redex is one of the five term rewrites. After the proof is accepted, nothing else rewrites the tree.
