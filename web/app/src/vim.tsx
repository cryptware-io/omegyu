import { useSyncExternalStore } from 'react';

export let bindings: typeof import('./vim-bindings') | undefined;

export async function loadVim() {
  bindings ??= await import('./vim-bindings');
}

const key = 'omegyu-vim';
const changed = 'omegyu-vim-change';
let fallback: boolean | undefined;

export function vimEnabled() {
  if (fallback !== undefined) return fallback;
  try {
    return localStorage.getItem(key) === 'true';
  } catch {
    return false;
  }
}

export function listenVim(update: () => void) {
  function sync(event: StorageEvent) {
    if (!event.key || event.key === key) {
      fallback = undefined;
      update();
    }
  }
  window.addEventListener(changed, update);
  window.addEventListener('storage', sync);
  return () => {
    window.removeEventListener(changed, update);
    window.removeEventListener('storage', sync);
  };
}

function toggle(on: boolean) {
  try {
    localStorage.setItem(key, String(on));
    fallback = undefined;
  } catch {
    fallback = on;
    // The preference still applies to the current tab.
  }
  window.dispatchEvent(new Event(changed));
}

export function useVim() {
  return useSyncExternalStore(listenVim, vimEnabled, () => false);
}

export function VimToggle({
  ready,
  on,
  mode,
  focus,
}: {
  ready: boolean;
  on: boolean;
  mode: string;
  focus: () => void;
}) {
  return (
    <label
      onPointerEnter={() => void loadVim().catch(() => {})}
      className="vim-toggle"
      title="Press i to insert, Escape for normal mode and gd to go to a definition."
    >
      <input
        type="checkbox"
        disabled={!ready}
        checked={on}
        onChange={(event) => {
          const checked = event.target.checked;
          toggle(checked);
          if (checked) requestAnimationFrame(focus);
        }}
      />
      Vim
      {on && (
        <span aria-hidden="true" className="vim-mode">
          {mode}
        </span>
      )}
    </label>
  );
}
