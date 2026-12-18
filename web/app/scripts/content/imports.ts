import { digest } from './cache.ts';

// Each project import occupies a line. Lean resolves the toolchain imports.
export function projectImports(source: string): string[] {
  return Array.from(
    source.matchAll(
      /^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+((?:Omegyu|Examples|Tests)(?:\.\w+)*)\b/gm,
    ),
    (match) => match[1]!,
  );
}

export type Module = {
  name: string;
  imports: Module[];
  key: string;
};

// Use the same import graph for the browser library, native reports and
// editor data. Each compiler keeps its own output format and cache.
export function projectModules(read: (name: string) => string) {
  const modules = new Map<string, Module>();
  const visiting = new Set<string>();
  function source(name: string, text: string): Module {
    const imports = projectImports(text).map(get);
    const key = digest(JSON.stringify([name, text, imports.map((m) => m.key)]));
    return { name, imports, key };
  }
  function get(name: string): Module {
    const existing = modules.get(name);
    if (existing) return existing;
    if (visiting.has(name)) throw new Error('Circular Lean import of ' + name);
    visiting.add(name);
    const mod = source(name, read(name));
    visiting.delete(name);
    modules.set(name, mod);
    return mod;
  }
  return { get, source };
}

export type Project = ReturnType<typeof projectModules>;
