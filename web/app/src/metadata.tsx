import { useLocation } from 'react-router';
import { usePageQuery } from './catalog';
import { absolute, home, markdownPath, pageAt } from './content/site';

const image = absolute('/omegyu.png');
const alt =
  'Omegyu chip with six layers for the compiler proof. Write EVM contracts and prove their behavior and gas bounds in Lean.';

export function Metadata() {
  const page = pageAt(useLocation().pathname);
  const query = new URLSearchParams(usePageQuery());
  if (!page)
    return (
      <>
        <title>Page not found | Omegyu</title>
        <meta name="robots" content="noindex" />
      </>
    );

  const url = absolute(page.path);
  const guide = 'slug' in page;
  const title =
    page === home
      ? 'Omegyu | Verified compilation from Lean to EVM bytecode'
      : page.title + ' | Omegyu';
  // A file selection changes the browser tab. Each static explorer has one canonical URL.
  const selection =
    page.path === '/source/'
      ? query.get('module') || query.get('folder')
      : page.path === '/artifacts/'
        ? query.get('file')
        : null;
  const structured = {
    '@context': 'https://schema.org',
    '@type': page === home ? 'WebSite' : guide ? 'TechArticle' : 'CollectionPage',
    url,
    name: page.title,
    description: page.summary,
    inLanguage: 'en',
    ...(guide && { headline: page.title, articleSection: page.group }),
    keywords: page.keywords,
    image,
  };
  return (
    <>
      <title>{selection ? selection + ' | ' + title : title}</title>
      <meta name="description" content={page.summary} />
      <meta name="keywords" content={page.keywords} />
      <meta name="robots" content="max-image-preview:large" />
      <link rel="canonical" href={url} />
      <link rel="alternate" type="text/markdown" href={absolute(markdownPath(page))} />
      <link rel="describedby" type="text/plain" href={absolute('/llms.txt')} />
      <meta property="og:site_name" content="Omegyu" />
      <meta property="og:type" content={guide ? 'article' : 'website'} />
      <meta property="og:title" content={title} />
      <meta property="og:description" content={page.summary} />
      <meta property="og:url" content={url} />
      <meta property="og:image" content={image} />
      <meta property="og:image:type" content="image/png" />
      <meta property="og:image:width" content="1200" />
      <meta property="og:image:height" content="630" />
      <meta property="og:image:alt" content={alt} />
      <meta name="twitter:card" content="summary_large_image" />
      <meta name="twitter:title" content={title} />
      <meta name="twitter:description" content={page.summary} />
      <meta name="twitter:image" content={image} />
      <meta name="twitter:image:alt" content={alt} />
      <script
        type="application/ld+json"
        dangerouslySetInnerHTML={{ __html: JSON.stringify(structured).replaceAll('<', '\\u003c') }}
      />
    </>
  );
}
