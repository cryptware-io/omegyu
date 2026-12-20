# Contribute to Omegyu

We accept only signed commits. Keep your pull request up to date with
`master` and use commit messages that describe only the changes.

## Prepare your change

1. [Set up a checkout](README.md#work-from-a-checkout) with the pinned
   toolchain.
2. Read the [repository instructions](AGENTS.md) and the
   [style guide](docs/style.md).
3. Update the code, tests and documentation together. Run the
   [Lean checks](lean/README.md#check-a-change) or [website checks](web/README.md)
   for the affected targets and review the diff.

## Sign each commit

Configure a Git signing key and use `git commit -S`. To sign every commit
in this checkout by default, run `git config commit.gpgsign true`.
The `-s` option adds a sign-off line and doesn't create a signature.

Use a precise subject that names the behavior or component you changed.
Add a body only when the change needs more detail. For example,
`Propagate static mode through delegated calls` tells reviewers which
calls changed and how.

Keep test results, skipped checks, progress updates and follow-up work
out of commit messages. Put relevant validation details in the pull
request description.

## Open a pull request

Target `master`. Before you request review and again before merging,
fetch the latest changes and check that your branch contains the tip of
`master`. If the upstream repository is named `origin`, run these commands.

```sh
git fetch origin
git merge-base --is-ancestor origin/master HEAD
git log --show-signature origin/master..HEAD
```

The ancestry check exits with status 0 when your branch is up to date.
If `master` has advanced, integrate its changes and repeat the checks.
Verify that every commit in the pull request is signed, including any
commits recreated by a rebase.
