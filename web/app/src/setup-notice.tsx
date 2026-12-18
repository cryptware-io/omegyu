import { useEffect, useState } from 'react';
import assets from './generated/checker.json';
import { stages, useSetup } from './setup';

const labels = {
  none: '',
  loading: 'Loading hover info',
  ready: 'Hover info ready',
  failed: 'Hover info unavailable',
};
const mb = (bytes: number) => (bytes / 1e6).toFixed(1);

function Icon({ state }: { state: 'loading' | 'ready' | 'failed' | 'warm' }) {
  return (
    <svg
      className={'setup-' + state}
      viewBox="0 0 20 20"
      width="17"
      height="17"
      stroke="currentColor"
      fill="none"
      strokeWidth="1.7"
      strokeLinecap="round"
      strokeLinejoin="round"
      aria-hidden="true"
    >
      {state === 'loading' ? (
        <path d="M10 2v10m-4-4 4 4 4-4M3 13v3a1 1 0 0 0 1 1h12a1 1 0 0 0 1-1v-3" />
      ) : state === 'warm' ? (
        <>
          <rect x="4" y="4" width="12" height="12" rx="2" />
          <path d="M8 4V2m4 2V2M8 18v-2m4 2v-2M4 8H2m2 4H2m16-4h-2m2 4h-2M8 8h4v4H8z" />
        </>
      ) : state === 'ready' ? (
        <>
          <circle cx="10" cy="10" r="8" />
          <path d="m6 10 2.5 2.5L14 7" />
        </>
      ) : (
        <>
          <circle cx="10" cy="10" r="8" />
          <path d="M10 6v5m0 3h.01" />
        </>
      )}
    </svg>
  );
}

// Keep the byte count, progress bar and accessible text on the same scale.
function progress(received: number, cached: number, downloadBytes?: number) {
  if (downloadBytes === undefined)
    return { title: 'Preparing Lean', label: 'Checking local files' };
  if (received < downloadBytes)
    return {
      title: downloadBytes === assets.bytes ? 'Downloading Lean' : 'Downloading missing files',
      label: mb(received) + ' / ' + mb(downloadBytes) + ' MB',
      value: received,
      max: downloadBytes,
    };
  if (!received && cached < assets.bytes)
    return {
      title: 'Starting Lean from cache',
      label: mb(cached) + ' MB from cache',
      value: cached,
      max: assets.bytes,
    };
  return {
    title: received ? 'Starting Lean' : 'Starting Lean from cache',
    label: received ? mb(received) + ' MB downloaded' : mb(cached) + ' MB from cache',
  };
}

export function SetupNotice() {
  const { phase, received, cached, downloadBytes, hints, failure } = useSetup();
  const [visible, show] = useState(false);
  const [dismissed, dismiss] = useState(false);
  const loading = phase !== 'ready' && phase !== 'idle' && phase !== 'failed';
  const waiting = hints === 'loading';
  const failed = phase === 'failed' || hints === 'failed';
  // A missing browser capability can fail before the worker posts progress.
  const startup = loading ? 'loading' : phase;
  useEffect(() => {
    if (startup !== 'loading' && startup !== 'failed') return;
    const timer = setTimeout(() => {
      show(true);
      dismiss(false);
    }, 0);
    return () => clearTimeout(timer);
  }, [startup]);
  useEffect(() => {
    if (loading) return;
    // Avoid flashing a notice on every file change when published hovers
    // are already available. Keep it on screen until both tasks finish.
    const timer = setTimeout(() => show(waiting), waiting ? 450 : failed ? 6500 : 3200);
    return () => clearTimeout(timer);
  }, [loading, waiting, failed]);
  if (!visible || dismissed || (phase === 'idle' && hints === 'none')) return null;
  const step = progress(received, cached, downloadBytes);
  const title = loading ? step.title : stages[phase] || labels[hints];
  const downloading = downloadBytes !== undefined && received < downloadBytes;
  const state = phase === 'idle' ? hints : phase;
  const icon =
    state === 'ready' || state === 'failed'
      ? state
      : downloading || phase === 'idle'
        ? 'loading'
        : 'warm';
  const { value, max } = step;
  return (
    <aside className="setup-notice" aria-label="Editor setup" data-phase={phase} data-icon={icon}>
      <div className="setup-line">
        <Icon state={icon} />
        <strong aria-live="polite">{title}</strong>
        {loading && value !== undefined && max !== undefined && (
          <span className="setup-percent">{Math.floor((100 * value) / max)}%</span>
        )}
        <button
          type="button"
          aria-label="Dismiss progress"
          title="Dismiss progress"
          onClick={() => dismiss(true)}
        >
          <svg
            width="16"
            height="16"
            viewBox="0 0 16 16"
            fill="none"
            stroke="currentColor"
            strokeWidth="1.5"
            strokeLinecap="round"
            aria-hidden="true"
          >
            <path d="M4 4l8 8m0-8-8 8" />
          </svg>
        </button>
      </div>
      {phase === 'failed' ? (
        <p>{failure}</p>
      ) : (
        phase !== 'idle' && (
          <>
            {loading && (
              <progress
                className="setup-track"
                value={value}
                max={max}
                aria-label={title}
                aria-valuetext={
                  value === undefined || max === undefined
                    ? title
                    : mb(value) + ' of ' + mb(max) + ' MB'
                }
              />
            )}
            <div className="setup-bytes">
              <span>{step.label}</span>
            </div>
          </>
        )
      )}
      {phase !== 'idle' && hints !== 'none' && (
        <div className="setup-line setup-hints" aria-live="polite">
          <Icon state={hints} />
          {labels[hints]}
        </div>
      )}
    </aside>
  );
}
