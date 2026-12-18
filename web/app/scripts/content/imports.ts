// Lake prepares the file's imports. Lean also needs the entry point after
// --run, followed by the arguments for main.
export function lakeLeanArgs(file: string, runWith?: string[]): string[] {
  const args = ['--wfail', 'lean', file, '--', '-DwarningAsError=true'];
  if (runWith) args.push('--run', file, ...runWith);
  return args;
}

// Each project import occupies a line. Lean resolves the toolchain imports.
export function projectImports(source: string): string[] {
  return Array.from(
    source.matchAll(/^import[ \t]+((?:Omegyu|Examples|Tests)(?:\.\w+)*)\b/gm),
    (match) => match[1]!,
  );
}
